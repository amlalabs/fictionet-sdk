module

public import AAuth.Trace

@[expose] public section

namespace AAuth

/-- A filter contributes one predicate visit for each input row. -/
def filterWithWork (keep : α → Bool) : List α → List α × Nat
  | [] => ([], 0)
  | row :: tail =>
    let (rows, visited) := filterWithWork keep tail
    (if keep row then row :: rows else rows, visited + 1)

theorem filter_work_refines (keep : α → Bool) (rows : List α) :
    filterWithWork keep rows = (rows.filter keep, rows.length) := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    cases retained : keep row <;> simp [filterWithWork, retained, ih]

/-- Count each row visited by the scheduler's four expiry filters. Subject
    records never expire in this profile and are unchanged by a tick. -/
def Servers.tickVisits (servers : Servers f p) (now : Time) : Nat :=
  (filterWithWork (Job.retainedAt now) servers.resource.jobs.rows).2 +
  (filterWithWork (Revoked.retainedAt now) servers.resource.revoked.rows).2 +
  (filterWithWork (fun row => isLive now row.deadline) servers.person.approvals.rows).2 +
  (filterWithWork (Revoked.retainedAt now) servers.person.revoked.rows).2

theorem tick_visits_bounded (p : Profile) (api : Interface f) (servers : Servers f p)
    (s : Stamp) (advance : servers.now.toNat ≤ s.now.toNat) :
    servers.step p api s .tick = .ok (servers.tick s.now, none) ∧
    (servers.tick s.now).resource.jobs.rows =
      (filterWithWork (Job.retainedAt s.now) servers.resource.jobs.rows).1 ∧
    (servers.tick s.now).resource.revoked.rows =
      (filterWithWork (Revoked.retainedAt s.now) servers.resource.revoked.rows).1 ∧
    (servers.tick s.now).person.approvals.rows =
      (filterWithWork (fun row => isLive s.now row.deadline) servers.person.approvals.rows).1 ∧
    (servers.tick s.now).person.revoked.rows =
      (filterWithWork (Revoked.retainedAt s.now) servers.person.revoked.rows).1 ∧
    servers.tickVisits s.now ≤ 4 * p.limits.entries := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Servers.step, Nat.not_lt_of_ge advance]
  · simp [Servers.tick, Resource.tick, Table.keep, filter_work_refines]
  · simp [Servers.tick, Resource.tick, Table.keep, filter_work_refines]
  · simp [Servers.tick, PersonServer.tick, Table.keep, filter_work_refines]
  · simp [Servers.tick, PersonServer.tick, Table.keep, filter_work_refines]
  · simp only [Servers.tickVisits, filter_work_refines]
    have jobs := servers.resource.jobs.bounded
    have resourceRevoked := servers.resource.revoked.bounded
    have approvals := servers.person.approvals.bounded
    have personRevoked := servers.person.revoked.bounded
    omega

/-- Count the list nodes inspected, including the first node past the cap. -/
def fitVisits : Nat → List α → Nat
  | _, [] => 0
  | 0, _ :: _ => 1
  | cap + 1, _ :: tail => 1 + fitVisits cap tail

theorem fit_visits_bound (cap : Nat) (rows : List α) :
    fitVisits cap rows ≤ min (cap + 1) rows.length := by
  induction rows generalizing cap with
  | nil => simp [fitVisits]
  | cons row tail ih =>
    cases cap with
    | zero => simp [fitVisits]
    | succ cap =>
      have bound := ih cap
      rw [Nat.le_min] at bound ⊢
      simp only [fitVisits, List.length_cons]
      omega

/-- Same short-circuit order as `List.all`, charging each outer visit and the inner scan. -/
def allWithWork (check : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true, 0)
  | entry :: rest =>
    let (passed, probes) := check entry
    if passed then
      let (all, later) := allWithWork check rest
      (all, 1 + probes + later)
    else (false, 1 + probes)

theorem all_work_refines (check : α → Bool × Nat) (rows : List α) (cap : Nat)
    (bounded : ∀ x ∈ rows, (check x).2 ≤ cap) :
    (allWithWork check rows).1 = rows.all (fun x => (check x).1) ∧
      (allWithWork check rows).2 ≤ rows.length * (cap + 1) := by
  induction rows with
  | nil => simp [allWithWork]
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have htail := ih (fun y hy => bounded y (by simp [hy]))
    cases hc : check x with
    | mk passed probes =>
      cases passed <;>
        simp [allWithWork, hc, htail.1, Nat.add_mul, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] at hx ⊢ <;> omega

def containsWithWork [BEq α] (rows : List α) (item : α) : Bool × Nat :=
  let (found, work) := findWithWork (· == item) rows
  (found.isSome, work)

theorem contains_work_refines {α : Type} [BEq α] [LawfulBEq α] (rows : List α) (item : α) :
    (containsWithWork rows item).1 = rows.contains item ∧
      (containsWithWork rows item).2 ≤ rows.length := by
  let table : Table α rows.length := ⟨rows, Nat.le_refl _⟩
  obtain ⟨found, work⟩ := find_work_refines_table table (· == item)
  have same : ((rows.find? (· == item)).isSome = true) ↔ rows.contains item = true := by
    simp
  exact ⟨by simpa [containsWithWork, found, Table.find, table] using Bool.eq_iff_iff.mpr same,
    by simpa [containsWithWork, table] using work⟩

def coverageWithWork (actual required : List Component) : Bool × Nat :=
  allWithWork (containsWithWork actual) required

theorem coverage_work_bound (p : Profile) (actual extra : List Component) (body : BodyCoverage)
    (actualFits : listFits p.limits.components actual = true)
    (extraFits : listFits p.limits.components extra = true) :
    let required := requiredComponents ++ extra ++
      (if body = .mandatory then [.contentDigest, .contentType] else [])
    ((coverageWithWork actual required).1 = true ↔ covers actual required) ∧
      (coverageWithWork actual required).2 ≤ (p.limits.components + 6) * (p.limits.components + 1) := by
  dsimp
  have actualBound := (list_fits_exact _ _).mp actualFits
  have extraBound := (list_fits_exact _ _).mp extraFits
  generalize h : requiredComponents ++ extra ++
    (if body = .mandatory then [.contentDigest, .contentType] else []) = required
  have requiredBound : required.length ≤ p.limits.components + 6 := by
    rw [← h]
    cases body <;> simp [requiredComponents] <;> omega
  obtain ⟨value, visits⟩ := all_work_refines (containsWithWork actual) required
    p.limits.components (fun item _ => Nat.le_trans (contains_work_refines actual item).2 actualBound)
  have agree (component : Component) :
      (containsWithWork actual component).1 = actual.contains component :=
    (contains_work_refines actual component).1
  exact ⟨by simp [coverageWithWork, value, covers, agree],
    Nat.le_trans visits (Nat.mul_le_mul_right _ requiredBound)⟩

def narrowsWithWork (granted source : OperationSet) : Bool × Nat :=
  if granted.vocabulary == source.vocabulary then
    allWithWork (containsWithWork source.operations) granted.operations
  else (false, 0)

theorem narrowing_work_bound (p : Profile) (granted source : OperationSet)
    (grantBound : setBound p granted) (sourceBound : setBound p source) :
    (narrowsWithWork granted source).1 = narrows granted source ∧
      (narrowsWithWork granted source).2 ≤ p.limits.operations * (p.limits.operations + 1) := by
  obtain ⟨value, visits⟩ := all_work_refines (containsWithWork source.operations) granted.operations
    p.limits.operations (fun item _ =>
      Nat.le_trans (contains_work_refines source.operations item).2 sourceBound)
  have agree (item : Name) :
      (containsWithWork source.operations item).1 = source.operations.contains item :=
    (contains_work_refines source.operations item).1
  have bound := Nat.le_trans visits (Nat.mul_le_mul_right (p.limits.operations + 1) grantBound)
  cases same : (granted.vocabulary == source.vocabulary)
  · simp [narrowsWithWork, narrows, same]
  · simp only [narrowsWithWork, narrows, same, ite_true, Bool.true_and]
    exact ⟨by simpa only [agree] using value, bound⟩

end AAuth

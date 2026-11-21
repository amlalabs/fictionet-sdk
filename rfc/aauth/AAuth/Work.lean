module

public import AAuth.Trace

@[expose] public section

namespace AAuth

/- States no RFC rule: work bound of the model. -/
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

/- States no RFC rule: work bound of the model. -/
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

/- States no RFC rule: work bound of the model. -/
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

/- States no RFC rule: work bound of the model. -/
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

/- States no RFC rule: work bound of the model. -/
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

/- States no RFC rule: work bound of the model. -/
def coverageWithWork (actual required : List Component) : Bool × Nat :=
  allWithWork (containsWithWork actual) required

/- States no RFC rule: work bound of the model. -/
def appendWithWork : List α → List α → List α × Nat
  | [], suffix => (suffix, 0)
  | entry :: rest, suffix =>
    let (result, visited) := appendWithWork rest suffix
    (entry :: result, visited + 1)

private theorem append_work_refines (left suffix : List α) :
    appendWithWork left suffix = (left ++ suffix, left.length) := by
  induction left with
  | nil => rfl
  | cons entry rest ih => simp [appendWithWork, ih]

/-- Required coverage constructs the same list as the HTTP validator and walks
    the fixed prefix and the configured extras once each. -/
theorem http_component_construction_work (p : Profile) (extra : List Component) (body : BodyCoverage)
    (admitted : listFits p.limits.components extra = true) :
    let (inner, innerVisits) := appendWithWork extra
      (if body = .mandatory then [.contentDigest, .contentType] else [])
    let (required, outerVisits) := appendWithWork requiredComponents inner
    required = httpRequiredComponents extra body ∧
      innerVisits + outerVisits ≤ p.limits.components + 4 := by
  have bound := (list_fits_exact _ _).mp admitted
  simp only [append_work_refines]
  exact ⟨rfl, Nat.add_le_add_right bound 4⟩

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

/- States no RFC rule: work bound of the model. -/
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

/- States no RFC rule: work bound of the model. -/
/-- Count the actual list inspections taken by HTTP validation, preserving
    the same early exits. The scalar signature checks and the adapter's digest
    verification are shared with the ordinary validator. -/
def validateHttpWithWork (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (extra : List Component) (body : BodyCoverage) : Except Error Unit × Nat :=
  match r.signature with
  | none => (.error .invalidSignature, 0)
  | some s =>
    let signatureFit := fitVisits p.limits.components s.covered
    if !listFits p.limits.components s.covered then (.error .invalidInput, signatureFit)
    else
      let fit := signatureFit + fitVisits p.limits.components extra
      if !listFits p.limits.components extra then (.error .invalidInput, fit)
      else
        let (covered, visits) := coverageWithWork s.covered (httpRequiredComponents extra body)
        let work := fit + visits
        if !covered then (.error .invalidInput, work)
        else match validateHttpProof p api now r key s with
          | .error reason => (.error reason, work)
          | .ok () =>
            match body with
            | .mandatory => (validateHttpBody api r, work)
            | .optional =>
              let (hasDigest, visits) := containsWithWork s.covered .contentDigest
              (if hasDigest then validateHttpBody api r else .ok (), work + visits)

/-- The metered validation agrees even on malformed or over-cap inputs. The
    list work depends on the configured cap alone, including when the input
    goes far beyond it. -/
theorem http_validation_work (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (extra : List Component) (body : BodyCoverage) :
    (validateHttpWithWork p api now r key extra body).1 = validateHttp p api now r key extra body ∧
    (validateHttpWithWork p api now r key extra body).2 ≤ httpListWorkBound p.limits.components := by
  cases signed : r.signature with
  | none => simp [validateHttpWithWork, validateHttp, signed, throw, throwThe, MonadExceptOf.throw]
  | some s =>
    have signatureVisits := Nat.le_trans (fit_visits_bound p.limits.components s.covered)
      (Nat.min_le_left ..)
    have extraVisits := Nat.le_trans (fit_visits_bound p.limits.components extra) (Nat.min_le_left ..)
    cases actualFits : listFits p.limits.components s.covered
    · simp [validateHttpWithWork, validateHttp, signed, actualFits, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind, httpListWorkBound]
      omega
    cases extraFits : listFits p.limits.components extra
    · simp [validateHttpWithWork, validateHttp, signed, actualFits, extraFits, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind, httpListWorkBound]
      omega
    obtain ⟨coverage, visits⟩ := coverage_work_bound p s.covered extra body actualFits extraFits
    change ((coverageWithWork s.covered (httpRequiredComponents extra body)).1 = true ↔
      covers s.covered (httpRequiredComponents extra body)) at coverage
    change (coverageWithWork s.covered (httpRequiredComponents extra body)).2 ≤ _ at visits
    cases passed : (coverageWithWork s.covered (httpRequiredComponents extra body)).1
    · have denied : ¬ covers s.covered (httpRequiredComponents extra body) := by
        simpa [passed] using coverage.symm
      simp [validateHttpWithWork, validateHttp, signed, actualFits, extraFits, passed, denied, throw,
        throwThe, MonadExceptOf.throw, bind, Except.bind, httpListWorkBound]
      omega
    · have covered : covers s.covered (httpRequiredComponents extra body) := coverage.mp passed
      cases proof : validateHttpProof p api now r key s with
      | error reason =>
        simp [validateHttpWithWork, validateHttp, signed, actualFits, extraFits, passed, covered,
          proof, bind, Except.bind, httpListWorkBound]
        omega
      | ok result =>
        cases result
        obtain ⟨hasDigest, digestVisits⟩ := contains_work_refines s.covered .contentDigest
        have digestBound := Nat.le_trans digestVisits ((list_fits_exact _ _).mp actualFits)
        cases body <;>
          simp [validateHttpWithWork, validateHttp, signed, actualFits, extraFits, passed, covered,
            proof, hasDigest, bind, Except.bind, pure, Except.pure, httpListWorkBound] <;> omega

/- States no RFC rule: work bound of the model. -/
/-- A local decision applies the expiry filters, scans for the pending URL and
    visits each live approval once if it records the first decision. -/
def PersonServer.decideWithWork (ps : PersonServer f p) (now : Time) (pending : Name)
    (decision : Decision) : PersonServer f p × Nat :=
  let live := ps.tick now
  let tick := (filterWithWork (fun row => isLive now row.deadline) ps.approvals.rows).2 +
    (filterWithWork (Revoked.retainedAt now) ps.revoked.rows).2
  let (found, searched) := findWithWork (fun row => row.pending == pending) live.approvals.rows
  match found with
  | none => (live, tick + searched)
  | some row =>
    if row.status.isSome then (live, tick + searched)
    else ({live with approvals :=
      live.approvals.change (fun row => row.pending == pending) {row with status := some decision}},
      tick + searched + live.approvals.rows.length)

theorem decision_work_bound (ps : PersonServer f p) (now : Time) (pending : Name)
    (decision : Decision) :
    (ps.decideWithWork now pending decision).1 = ps.decide now pending decision ∧
    (ps.decideWithWork now pending decision).2 ≤ 4 * p.limits.entries := by
  have initialApprovals := ps.approvals.bounded
  have initialRevoked := ps.revoked.bounded
  have liveApprovals := (ps.tick now).approvals.bounded
  obtain ⟨same, probes⟩ :=
    find_work_refines_table (ps.tick now).approvals (fun row => row.pending == pending)
  cases found : (ps.tick now).approvals.find (fun row => row.pending == pending) with
  | none =>
    simpa only [PersonServer.decideWithWork, PersonServer.decide, filter_work_refines,
      same, found, true_and] using
      (show ps.approvals.rows.length + ps.revoked.rows.length +
          (findWithWork (fun row => row.pending == pending) (ps.tick now).approvals.rows).2 ≤
            4 * p.limits.entries by omega)
  | some row =>
    cases recorded : row.status.isSome <;>
      simp [PersonServer.decideWithWork, PersonServer.decide, filter_work_refines, same,
        found, recorded] <;> omega

theorem scheduled_decision_work_bound (servers : Servers f p) (api : Interface f)
    (s : Stamp) (pending : Name) (decision : Decision) (clock : servers.now.toNat ≤ s.now.toNat) :
    let (person, visits) := servers.person.decideWithWork s.now pending decision
    servers.step p api s (.decide pending decision) =
      .ok ({ servers.tick s.now with person }, none) ∧
      servers.tickVisits s.now + visits ≤ 8 * p.limits.entries := by
  obtain ⟨agrees, decisionBound⟩ := decision_work_bound servers.person s.now pending decision
  have tickBound := (tick_visits_bounded p api servers s clock).2.2.2.2.2
  change servers.step p api s (.decide pending decision) =
    .ok ({ servers.tick s.now with person := (servers.person.decideWithWork s.now pending decision).1 },
      none) ∧
    servers.tickVisits s.now + (servers.person.decideWithWork s.now pending decision).2 ≤
      8 * p.limits.entries
  constructor
  · simp only [Servers.step, Nat.not_lt_of_ge clock, ite_false, agrees]
  · omega

end AAuth

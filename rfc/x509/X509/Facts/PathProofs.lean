import X509.Facts.Algorithms
import X509.Spec.PathSpec

section

namespace X509Spec.Path

open Classical

theorem checkCertificate_ok_iff {cfg time state cert final policies} :
    checkCertificate cfg time state cert final policies = .ok () ↔
      BasicOk cfg time state cert final policies := by
  unfold checkCertificate BasicOk
  by_cases a : certificateOk cfg cert <;> by_cases b : issuedBy cfg state cert <;>
    by_cases c : signatureValid cfg state cert <;> by_cases d : validAt time cert <;>
    by_cases e : revocationOk cfg.revocation time state cert <;>
    by_cases f : namesAllowed cfg state cert final <;>
    by_cases g : state.counters.explicit > 0 ∨ policies ≠ [] <;>
    simp [a, b, c, d, e, f, g]

theorem checkIntermediate_ok_iff {cfg state cert} :
    checkIntermediate cfg state cert = .ok () ↔ IntermediateOk cfg state cert := by
  unfold checkIntermediate IntermediateOk
  by_cases a : mappingsOk cert <;> by_cases b : caAuthorized cfg cert <;>
    by_cases c : pathLengthOk cfg state cert <;>
    by_cases d : KeyUsageAllows cert .certificateSignature <;>
    simp [a, b, c, d]

theorem walk_ok_iff {cfg time state path result} :
    walk cfg time path.target state path.intermediates = .ok result ↔
      Processes cfg time state path result := by
  obtain ⟨intermediates, target⟩ := path
  induction intermediates generalizing state with
  | nil =>
    constructor
    · intro h
      simp only [walk] at h
      cases hc : checkCertificate cfg time state target true
          (certificatePolicies cfg state target true) with
      | error failure => simp [hc, bind, Except.bind] at h
      | ok value =>
        cases value
        simp only [hc, bind, Except.bind] at h
        split at h
        · cases h
          exact .target (checkCertificate_ok_iff.mp hc) ‹_›
        · contradiction
    · intro h
      cases h with
      | target basic finished =>
        simp [walk, bind, Except.bind, checkCertificate_ok_iff.mpr basic, finished]
  | cons cert rest ih =>
    constructor
    · intro h
      simp only [walk] at h
      cases hc : checkCertificate cfg time state cert false
          (certificatePolicies cfg state cert false) with
      | error failure => simp [hc, bind, Except.bind] at h
      | ok value =>
        cases value
        cases hi : checkIntermediate cfg state cert with
        | error failure => simp [hc, hi, bind, Except.bind] at h
        | ok value =>
          cases value
          simp only [hc, hi, bind, Except.bind] at h
          exact .intermediate (checkCertificate_ok_iff.mp hc) (checkIntermediate_ok_iff.mp hi)
            (ih.mp h)
    · intro h
      cases h with
      | intermediate basic prepared following =>
        simp [walk, bind, Except.bind, checkCertificate_ok_iff.mpr basic,
          checkIntermediate_ok_iff.mpr prepared, ih.mpr following]

theorem validate_ok_iff {cfg anchor time path result} :
    validate cfg anchor time path = .ok result ↔ Validates cfg anchor time path result := by
  by_cases input : InputsOk anchor time path <;> simp [validate, Validates, input, walk_ok_iff]

/-- Every stage finishes at the target, returns an error or consumes one
intermediate. This also describes the stage when an input check fails. -/
theorem walk_progress (cfg : Config) (time : DateTime) (target : Parsed)
    (state : State) (pending : List Parsed) :
    (∃ failure, walk cfg time target state pending = .error failure) ∨
    (pending = [] ∧ ∃ result, walk cfg time target state pending = .ok result) ∨
    ∃ cert rest, pending = cert :: rest ∧ rest.length < pending.length ∧
      walk cfg time target state pending =
        walk cfg time target (nextState cfg state cert (certificatePolicies cfg state cert false)) rest := by
  cases pending with
  | nil =>
    cases walk cfg time target state [] with
    | error failure => exact Or.inl ⟨failure, rfl⟩
    | ok result => exact Or.inr (Or.inl ⟨rfl, result, rfl⟩)
  | cons cert rest =>
    cases h : checkCertificate cfg time state cert false (certificatePolicies cfg state cert false) with
    | error failure => exact Or.inl ⟨failure, by simp [walk, h, bind, Except.bind]⟩
    | ok value =>
      cases value
      cases hi : checkIntermediate cfg state cert with
      | error failure => exact Or.inl ⟨failure, by simp [walk, h, hi, bind, Except.bind]⟩
      | ok value =>
        cases value
        exact Or.inr (Or.inr ⟨cert, rest, rfl, by simp, by simp [walk, h, hi, bind, Except.bind]⟩)

/- No RFC rule: a measure or relation used by the proofs about path validation -/
def PolicyLevel.Bounded (level : PolicyLevel) (width references : Nat) : Prop :=
  level.length ≤ width ∧
    ∀ node ∈ level, node.expected.length ≤ references ∧ node.parents.length ≤ references

private theorem expecting_length_le (level : PolicyLevel) (oid : Oid) :
    (PolicyLevel.expecting level oid).length ≤ level.length := by
  simpa [PolicyLevel.expecting, PolicyLevel.oids] using
    List.length_filter_le (p := fun node : PolicyNode => node.expected.contains oid) level

theorem processPolicies_bounded {alphabet previous asserted allowAny references}
    (previousFits : previous.length ≤ references) (positive : 0 < references) :
    PolicyLevel.Bounded (processPolicies alphabet previous asserted allowAny)
      alphabet.length references := by
  refine ⟨List.length_filterMap_le _ _, ?_⟩
  intro node mem
  simp only [processPolicies, List.mem_filterMap] at mem
  obtain ⟨oid, _, emitted⟩ := mem
  have singletonFits : 1 ≤ references := positive
  split at emitted <;> split at emitted
  · cases emitted
    exact ⟨singletonFits, singletonFits⟩
  · contradiction
  · cases emitted
    exact ⟨singletonFits, Nat.le_trans (expecting_length_le previous oid) previousFits⟩
  · contradiction

theorem applyMappings_bounded {alphabet level mappings allowed references}
    (bound : PolicyLevel.Bounded level alphabet.length references)
    (mappingFits : mappings.length ≤ references) (positive : 0 < references) :
    PolicyLevel.Bounded (applyMappings alphabet level mappings allowed)
      alphabet.length references := by
  refine ⟨List.length_filterMap_le _ _, ?_⟩
  intro node mem
  simp only [applyMappings, List.mem_filterMap] at mem
  obtain ⟨oid, _, emitted⟩ := mem
  have foundFits {found : PolicyNode} (foundAt : level.find? (fun node => node.oid == oid) = some found) :=
    bound.2 found (List.mem_of_find?_eq_some foundAt)
  have subjectsFit :
      ((mappings.filter fun pair => pair.1 == oid).map Prod.snd).length ≤ references := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) mappingFits
  split at emitted
  · exact foundFits emitted
  · split at emitted
    · split at emitted
      · rename_i found foundAt
        injection emitted with eq
        subst node
        exact ⟨subjectsFit, (foundFits foundAt).2⟩
      · split at emitted
        · injection emitted with eq
          subst node
          exact ⟨subjectsFit, positive⟩
        · contradiction
    · contradiction

/- No RFC rule: a measure or relation used by the proofs about path validation -/
/-- The scope counts distinct policy names and mapping pairs in the
actual submitted path. It imposes no extra path-length cutoff. -/
def Candidate.referenceBudget (path : Candidate) : Nat :=
  max path.policyAlphabet.length ((path.certificates.flatMap policyMappings).length + 1)

private theorem mapping_fits {path : Candidate} {cert : Parsed}
    (member : cert ∈ path.certificates) : (policyMappings cert).length ≤ path.referenceBudget := by
  have contribution : ∀ {certs : List Parsed}, cert ∈ certs →
      (policyMappings cert).length ≤ (certs.flatMap policyMappings).length := by
    intro certs
    induction certs with
    | nil => simp
    | cons head tail ih =>
      intro mem
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp mem with same | later
      · subst head
        omega
      · have := ih later
        omega
  have budget : (path.certificates.flatMap policyMappings).length + 1 ≤ path.referenceBudget :=
    Nat.le_max_right ..
  have := contribution member
  omega

private theorem referenceBudget_pos (path : Candidate) : 0 < path.referenceBudget :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_max_right ..)

private theorem alphabet_nonempty (path : Candidate) : 0 < path.policyAlphabet.length := by
  apply List.length_pos_of_mem (a := oidAnyPolicy)
  exact List.mem_eraseDups.mpr (List.mem_cons_self ..)

theorem asserted_in_alphabet {path : Candidate} {cert : Parsed} {oid : Oid}
    (member : cert ∈ path.certificates) (policy : oid ∈ assertedPolicies cert) :
    oid ∈ path.policyAlphabet :=
  List.mem_eraseDups.mpr (List.mem_cons_of_mem _
    (List.mem_flatMap_of_mem member (List.mem_append_left _ policy)))

theorem mapping_in_alphabet {path : Candidate} {cert : Parsed} {pair : Oid × Oid}
    (member : cert ∈ path.certificates) (policy : pair ∈ policyMappings cert) :
    pair.1 ∈ path.policyAlphabet ∧ pair.2 ∈ path.policyAlphabet := by
  constructor <;> apply List.mem_eraseDups.mpr <;> apply List.mem_cons_of_mem
  · exact List.mem_flatMap_of_mem member (List.mem_append_right _
      (List.mem_flatMap_of_mem policy (by simp)))
  · exact List.mem_flatMap_of_mem member (List.mem_append_right _
      (List.mem_flatMap_of_mem policy (by simp)))

/- No RFC rule: a measure or relation used by the proofs about path validation -/
/-- Reachability overapproximates the running validator by allowing any
intermediate to advance. Each input certificate is consumed at most once. -/
inductive Reachable (cfg : Config) (anchor : TrustAnchor) (path : Candidate) :
    State → List Parsed → Prop
  | start : Reachable cfg anchor path (initialState cfg anchor path) path.intermediates
  | next {state cert rest} : Reachable cfg anchor path state (cert :: rest) →
      Reachable cfg anchor path (nextState cfg state cert (certificatePolicies cfg state cert false)) rest

theorem reachable_memory {cfg anchor path state pending}
    (run : Reachable cfg anchor path state pending) :
    state.previous.reverse ++ pending = path.intermediates ∧
    state.alphabet = path.policyAlphabet ∧
    state.policies.length ≤ state.previous.length + 1 ∧
    ∀ level ∈ state.policies, PolicyLevel.Bounded level state.alphabet.length path.referenceBudget := by
  induction run with
  | start =>
    refine ⟨rfl, rfl, Nat.le_refl _, ?_⟩
    simp only [initialState, List.mem_singleton]
    rintro level rfl
    refine ⟨alphabet_nonempty path, ?_⟩
    simp [rootPolicy, Nat.succ_le_of_lt (referenceBudget_pos path)]
  | @next state cert rest _ ih =>
    obtain ⟨partition, alphabet, depth, levels⟩ := ih
    have certIn : cert ∈ path.certificates := by
      simp only [Candidate.certificates, ← partition]
      simp
    have width : (PolicyGraph.frontier state.policies).length ≤ state.alphabet.length := by
      cases graph : state.policies with
      | nil => simp [PolicyGraph.frontier]
      | cons head tail => exact (levels head (by simp [graph])).1
    have current : PolicyLevel.Bounded (certificatePolicies cfg state cert false)
        state.alphabet.length path.referenceBudget := by
      apply processPolicies_bounded (Nat.le_trans width ?_) (referenceBudget_pos path)
      rw [alphabet]
      exact Nat.le_max_left ..
    refine ⟨by simpa [nextState, List.append_assoc] using partition, alphabet, ?_, ?_⟩
    · simp only [nextState, PolicyGraph.advance, List.length_cons]
      split <;> simp
      omega
    · simp only [nextState, PolicyGraph.advance]
      intro level mem
      split at mem
      · simp at mem
      · rcases List.mem_cons.mp mem with rfl | previous
        · exact applyMappings_bounded current (mapping_fits certIn) (referenceBudget_pos path)
        · exact levels level previous

/-- A level contains at most one row per alphabet slot and at most this
many OID references in total. OID contents are borrowed from the input. -/
theorem level_reference_count {level : PolicyLevel} {width references : Nat}
    (bounded : PolicyLevel.Bounded level width references) :
    (PolicyLevel.parents level).length ≤ width * references ∧
    (PolicyLevel.expectations level).length ≤ width * references := by
  have count (refs : PolicyNode → List Oid) (fit : ∀ node ∈ level, (refs node).length ≤ references) :
      (level.flatMap refs).length ≤ level.length * references := by
    clear bounded
    induction level with
    | nil => simp
    | cons head tail ih =>
      simp only [List.flatMap_cons, List.length_cons, List.length_append, Nat.add_mul]
      have h := fit head (List.mem_cons_self ..)
      have t := ih (fun node mem => fit node (List.mem_cons_of_mem _ mem))
      omega
  exact ⟨Nat.le_trans (count PolicyNode.parents (fun node mem => (bounded.2 node mem).2))
      (Nat.mul_le_mul_right _ bounded.1),
    Nat.le_trans (count PolicyNode.expected (fun node mem => (bounded.2 node mem).1))
      (Nat.mul_le_mul_right _ bounded.1)⟩

theorem processed_target_key {cfg time state path result}
    (valid : Processes cfg time state path result) :
    result.publicKey.subjectPublicKey = path.target.tbs.subjectPublicKeyInfo.subjectPublicKey ∧
    result.publicKey.algorithm.algorithm = path.target.tbs.subjectPublicKeyInfo.algorithm.algorithm := by
  induction valid with
  | target => exact ⟨rfl, rfl⟩
  | intermediate _ _ _ next => exact next

theorem processed_target_decoded {cfg time state path result}
    (run : Processes cfg time state path result) : path.target.Valid cfg.recognition := by
  induction run with
  | target basic _ => exact basic.1.1
  | intermediate _ _ _ ih => exact ih

/- No RFC rule: a measure or relation used by the proofs about path validation -/
/-- Policy work counts list cells inspected or emitted and treats an OID
comparison as one call. Each alphabet slot scans the declarations and
frontier and inspects the frontier's expectation lists. At wrap-up, each
row in one level may scan all parent references from the adjacent level.
The last term also covers deduplicating and intersecting the user policies.
The path uses at most one signature and status check per certificate,
and tests each preceding CA's name constraints at most once per event.
The implementation of each delegated comparison or PKI primitive has its
own work cost. -/
def certificateWork (cfg : Config) (state : State) (cert : Parsed)
    (references : Nat) (final : Bool) : Nat :=
  let width := state.alphabet.length
  let inputs := cert.contents.length + (assertedPolicies cert).length + (policyMappings cert).length
  let forward := 16 * (width + 1) * (inputs + (width + 1) * (references + 1))
  let wrapRows := (state.policies.length + 1) * (width + 1) + cfg.initialPolicies.length + 1
  let wrap := if final then
    8 * (state.policies.length + 1) * (width + 1)^2 * (references + 1) + 4 * wrapRows^2
    else 0
  16 + state.previous.length + forward + wrap

/-- Bound the charged work of a certificate event by the submitted path's
size and the configured user policy list, without an expanded policy tree. -/
theorem reachable_certificate_work {cfg anchor path state pending}
    (run : Reachable cfg anchor path state pending) (cert : Parsed) (final : Bool) :
    certificateWork cfg state cert path.referenceBudget final ≤
      let width := path.policyAlphabet.length
      let depth := path.certificates.length
      let inputs := cert.contents.length + (assertedPolicies cert).length + (policyMappings cert).length
      let forward := 16 * (width + 1) * (inputs + (width + 1) * (path.referenceBudget + 1))
      let wrapRows := (depth + 1) * (width + 1) + cfg.initialPolicies.length + 1
      16 + depth + forward +
        (8 * (depth + 1) * (width + 1)^2 * (path.referenceBudget + 1) + 4 * wrapRows^2) := by
  obtain ⟨split, alphabet, graph, _⟩ := reachable_memory run
  have previousBound : state.previous.length + 1 ≤ path.certificates.length := by
    have sizes := congrArg List.length split
    simp only [List.length_append, List.length_reverse] at sizes
    simp only [Candidate.certificates, List.length_append, List.length_singleton]
    omega
  have depthBound := Nat.le_trans graph previousBound
  let width := path.policyAlphabet.length
  have rowsBound :
      (state.policies.length + 1) * (width + 1) + cfg.initialPolicies.length + 1 ≤
      (path.certificates.length + 1) * (width + 1) + cfg.initialPolicies.length + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right depthBound 1)) _) _
  unfold certificateWork
  rw [alphabet]
  apply Nat.add_le_add
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by omega) _) _
  · split
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right depthBound 1)))
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rowsBound _)
    · exact Nat.zero_le _

end X509Spec.Path

end

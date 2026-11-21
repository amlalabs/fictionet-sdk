import Charsets.Iso2022

/-! Current graphic designations have one row per configured element.
ISO/IEC 2022 14.2/14.3 replaces a designation; it does not retain the
designation history. Sparse rows also preserve extension registers whose
trusted configuration supplies additional element numbers. -/

namespace Charsets.Iso2022

theorem find_without_element (rows : List (Nat × Nat)) (i j : Nat) (different : j ≠ i) :
    (rows.filter (fun row => row.1 != i)).find? (fun row => row.1 == j) =
      rows.find? (fun row => row.1 == j) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    by_cases removed : row.1 = i <;> by_cases found : row.1 = j
    all_goals try omega
    all_goals simp_all

/-- Exact pointwise agreement with the prior function-update semantics. -/
theorem State.designate_graphic (st : State) (kind : Kind) (graphic : kind.isGraphic = true)
    (i r j : Nat) :
    (st.designate kind i r).g j = if j == i then some r else st.g j := by
  cases kind <;> simp only [Kind.isGraphic] at graphic
  all_goals try cases graphic
  all_goals
    by_cases same : j = i
    · simp [State.designate, State.g, same]
    · have ij : (i == j) = false := by simp [Ne.symm same]
      have ji : (j == i) = false := by simp [same]
      simp only [State.designate, State.g, List.find?_cons, ij, ji, Bool.false_eq_true, ↓reduceIte]
      rw [find_without_element _ i j same]

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def State.Within (allowed : List Nat) (st : State) : Prop :=
  (st.graphics.map (·.1)).Nodup ∧ (st.graphics.map (·.1)) ⊆ allowed

theorem State.within_bound {allowed : List Nat} {st : State} (within : st.Within allowed) :
    st.graphics.length ≤ allowed.length := by
  simpa only [List.length_map] using within.1.length_le_of_subset within.2

theorem State.designate_within {allowed : List Nat} {st : State} (within : st.Within allowed)
    (kind : Kind) (i r : Nat) (configured : i ∈ allowed) :
    (st.designate kind i r).Within allowed := by
  have unique : (List.map Prod.fst (st.graphics.filter (fun row => row.1 != i))).Nodup :=
    (List.filter_sublist.map Prod.fst).nodup within.1
  have absent : i ∉ List.map Prod.fst (st.graphics.filter (fun row => row.1 != i)) := by
    simp only [List.mem_map, List.mem_filter]
    rintro ⟨row, ⟨_, different⟩, equal⟩
    simp_all
  have bounded : (List.map Prod.fst (st.graphics.filter (fun row => row.1 != i))) ⊆ allowed := by
    intro x member
    obtain ⟨row, member, equal⟩ := List.mem_map.mp member
    exact within.2 (List.mem_map.mpr ⟨row, (List.mem_filter.mp member).1, equal⟩)
  cases kind <;> simp only [State.designate, State.Within]
  all_goals first
    | exact within
    | exact ⟨List.nodup_cons.mpr ⟨absent, unique⟩,
        by intro x member; rcases List.mem_cons.mp member with rfl | member
           · exact configured
           · exact bounded member⟩

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def Register.elements (reg : Register) : List Nat := 0 :: reg.designations.map (·.element)

theorem initial_within (reg : Register) (T : StringType) : T.initial.Within reg.elements := by
  simp [StringType.initial, State.Within, Register.elements]

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- The state updates the reader uses: designation and invocation. A
designation comes from the configured register, even when input repeats it. -/
inductive StateTransition (reg : Register) : State → State → Prop where
  | designate (before : State) (d : Designation) (configured : d ∈ reg.designations) :
      StateTransition reg before (before.designate d.kind d.element d.entry)
  | invoke (before : State) (element : Nat) :
      StateTransition reg before { before with gl := element }

/-- The exact designation selector used by `read` produces an allowed
state transition, including repetitions and trusted extension entries. -/
theorem selected_designation {reg : Register} {T : StringType} {rest : List Nat}
    {d : Designation} (selected : reg.designation? T rest = some d) (st : State) :
    StateTransition reg st (st.designate d.kind d.element d.entry) := by
  exact .designate st d (List.mem_of_find?_eq_some selected)

theorem stateTransition_within {reg : Register} {before after : State}
    (transition : StateTransition reg before after) (within : before.Within reg.elements) :
    after.Within reg.elements := by
  cases transition with
  | designate d configured =>
    exact State.designate_within within d.kind d.element d.entry
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d, configured, rfl⟩))
  | invoke element => exact within

/- States no RFC rule: work bound or proof helper about the spec functions. -/
inductive StateRun (reg : Register) (T : StringType) : State → Prop where
  | initial : StateRun reg T T.initial
  | step {before after : State} : StateRun reg T before → StateTransition reg before after →
      StateRun reg T after

theorem stateRun_bound {reg : Register} {T : StringType} {st : State}
    (reachable : StateRun reg T st) :
    st.Within reg.elements ∧ st.graphics.length ≤ reg.elements.length := by
  have within : st.Within reg.elements := by
    induction reachable with
    | initial => exact initial_within reg T
    | step previous transition ih => exact stateTransition_within transition ih
  exact ⟨within, State.within_bound within⟩

namespace Work

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def lookup (rows : List (Nat × Nat)) (element : Nat) : Nat :=
  match rows with
  | [] => 1
  | row :: rest => 1 + if row.1 == element then 0 else lookup rest element

theorem lookup_bound (rows : List (Nat × Nat)) (element : Nat) :
    lookup rows element ≤ rows.length + 1 := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row rest ih => simp only [lookup, List.length_cons]; split <;> omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def designate (st : State) (kind : Kind) : Nat :=
  if kind.isGraphic then st.graphics.length + 2 else 1

theorem reachable_lookup_bound {reg : Register} {T : StringType} {st : State}
    (reachable : StateRun reg T st) (element : Nat) :
    lookup st.graphics element ≤ reg.elements.length + 1 := by
  have := (stateRun_bound reachable).2
  have := lookup_bound st.graphics element
  omega

theorem reachable_designate_bound {reg : Register} {T : StringType} {st : State}
    (reachable : StateRun reg T st) (kind : Kind) :
    designate st kind ≤ reg.elements.length + 2 := by
  have := (stateRun_bound reachable).2
  simp only [designate]
  split <;> omega

end Work

#print axioms State.designate_graphic
#print axioms stateRun_bound
#print axioms Work.reachable_lookup_bound
#print axioms Work.reachable_designate_bound

end Charsets.Iso2022

import Charsets.Iso2022Work

/-! Reader work at the configured callback boundary. A register's
`assigned`/`control` and a string type's `defines`/`csi` are trusted functions.
Their invocation is one operation in this metric; their implementations need
their own costs. Prefix matching, CSI scanning, and current graphic binding
lookup are charged by consumed cells and configured table sizes.
-/

namespace Charsets.Iso2022.ReadWork

/- States no RFC rule: work bound or proof helper about the spec functions. -/
structure Next where
  state : State
  rest : List Nat
  output : Option Elem

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- One iteration of `read`, retaining the suffix so scan work can be
charged to the octets it actually consumed. -/
def next (reg : Register) (T : StringType) (area : SsArea) (st : State) : List Nat → Option Next
  | [] => none
  | b :: rest =>
    if b == 0x1B then
      match reg.designation? T rest with
      | some d => some ⟨st.designate d.kind d.element d.entry, rest.drop d.octets.length, none⟩
      | none => none
    else
      match st.function reg b with
      | some (r, .character) => some ⟨st, rest, some (.control r b)⟩
      | some (_, .lockingShift i) => some ⟨{ st with gl := i }, rest, none⟩
      | some (_, .singleShift i) =>
        match st.set? reg i with
        | some (r, e) =>
          match ssElem area r e rest with
          | some (x, rest') => some ⟨st, rest', some x⟩
          | none => none
        | none => none
      | some (r, .csi) =>
        match csiElem T r rest with
        | some (x, rest') => some ⟨st, rest', some x⟩
        | none => none
      | none =>
        if inRange 0x20 0x7F b then
          match st.set? reg st.gl with
          | some (r, e) =>
            match glElem T r e b rest with
            | some (x, rest') => some ⟨st, rest', some x⟩
            | none => none
          | none => none
        else none

theorem read_next (reg : Register) (T : StringType) (area : SsArea) (st : State)
    (fuel b : Nat) (rest : List Nat) :
    read reg T area (fuel + 1) st (b :: rest) =
      match next reg T area st (b :: rest) with
      | none => none
      | some n => (read reg T area fuel n.state n.rest).map (n.output.toList ++ ·) := by
  by_cases esc : (b == 0x1B) = true
  · cases hd : reg.designation? T rest <;> simp [read, next, esc, hd]
  · cases hf : st.function reg b with
    | none =>
      by_cases graphic : inRange 0x20 0x7F b = true
      · cases hs : st.set? reg st.gl with
        | none => simp [read, next, esc, hf, graphic, hs]
        | some pair =>
          rcases pair with ⟨r, e⟩
          cases hp : glElem T r e b rest <;> simp [read, next, esc, hf, graphic, hs, hp]
      · simp [read, next, esc, hf, graphic]
    | some pair =>
      rcases pair with ⟨r, fn⟩
      cases fn with
      | character => simp [read, next, esc, hf]
      | lockingShift i => simp [read, next, esc, hf]
      | singleShift i =>
        cases hs : st.set? reg i with
        | none => simp [read, next, esc, hf, hs]
        | some pair =>
          rcases pair with ⟨registration, e⟩
          cases hp : ssElem area registration e rest <;> simp [read, next, esc, hf, hs, hp]
      | csi => cases hp : csiElem T r rest <;> simp [read, next, esc, hf, hp]

theorem ssElem_suffix {area : SsArea} {r : Nat} {e : Entry} {input rest : List Nat} {x : Elem}
    (read : ssElem area r e input = some (x, rest)) : rest.length ≤ input.length := by
  unfold ssElem at read
  split at read
  · dsimp only at read
    split at read
    · cases read; simp only [List.length_drop]; omega
    · cases read
  · dsimp only at read
    split at read
    · cases read; simp only [List.length_drop]; omega
    · cases read

theorem glElem_suffix {T : StringType} {r b : Nat} {e : Entry} {input rest : List Nat} {x : Elem}
    (read : glElem T r e b input = some (x, rest)) : rest.length ≤ input.length := by
  unfold glElem at read
  split at read
  · cases read; exact Nat.le_refl _
  · split at read
    · split at read
      · cases read; exact Nat.le_refl _
      · cases read
    · split at read
      · split at read
        · cases read; exact Nat.le_refl _
        · cases read
      · split at read
        · split at read
          · cases read; simp
          · cases read
        · cases read

theorem csiElem_suffix {T : StringType} {r : Nat} {input rest : List Nat} {x : Elem}
    (read : csiElem T r input = some (x, rest)) : rest.length ≤ input.length := by
  unfold csiElem at read
  dsimp only at read
  split at read
  · rename_i final after matched
    split at read
    · cases read
      have length := congrArg List.length matched
      simp only [List.length_drop, List.length_cons] at length
      omega
    · cases read
  · cases read

theorem next_consumes {reg : Register} {T : StringType} {area : SsArea} {st : State}
    {input : List Nat} {n : Next} (selected : next reg T area st input = some n) :
    n.rest.length < input.length := by
  cases input with
  | nil => simp [next] at selected
  | cons b rest =>
    by_cases esc : (b == 0x1B) = true
    · simp only [next, esc, ↓reduceIte] at selected
      split at selected
      · cases selected; simp only [List.length_drop, List.length_cons]; omega
      · cases selected
    · cases hf : st.function reg b with
      | none =>
        simp [next, esc, hf] at selected
        obtain ⟨_, selected⟩ := selected
        split at selected
        · split at selected
          · rename_i x suffix parsed
            have shorter := glElem_suffix parsed
            cases selected; simp only [List.length_cons]; omega
          · cases selected
        · cases selected
      | some pair =>
        rcases pair with ⟨registration, fn⟩
        cases fn with
        | character => simp [next, esc, hf] at selected; cases selected; simp
        | lockingShift i => simp [next, esc, hf] at selected; cases selected; simp
        | singleShift i =>
          simp [next, esc, hf] at selected
          split at selected
          · split at selected
            · rename_i x suffix parsed
              have shorter := ssElem_suffix parsed
              cases selected; simp only [List.length_cons]; omega
            · cases selected
          · cases selected
        | csi =>
          simp [next, esc, hf] at selected
          split at selected
          · rename_i x suffix parsed
            have shorter := csiElem_suffix parsed
            cases selected; simp only [List.length_cons]; omega
          · cases selected

theorem next_within {reg : Register} {T : StringType} {area : SsArea} {st : State}
    {input : List Nat} {n : Next} (selected : next reg T area st input = some n)
    (within : st.Within reg.elements) : n.state.Within reg.elements := by
  cases input with
  | nil => simp [next] at selected
  | cons b rest =>
    by_cases esc : (b == 0x1B) = true
    · simp only [next, esc, ↓reduceIte] at selected
      split at selected
      · rename_i d configured
        cases selected
        exact stateTransition_within (selected_designation configured st) within
      · cases selected
    · cases hf : st.function reg b with
      | none =>
        simp [next, esc, hf] at selected
        obtain ⟨_, selected⟩ := selected
        split at selected
        · split at selected
          · cases selected; exact within
          · cases selected
        · cases selected
      | some pair =>
        rcases pair with ⟨registration, fn⟩
        cases fn with
        | character => simp [next, esc, hf] at selected; cases selected; exact within
        | lockingShift i => simp [next, esc, hf] at selected; cases selected; exact within
        | singleShift i =>
          simp [next, esc, hf] at selected
          split at selected
          · split at selected
            · cases selected; exact within
            · cases selected
          · cases selected
        | csi =>
          simp [next, esc, hf] at selected
          split at selected
          · cases selected; exact within
          · cases selected

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- Register rebuilding, lookup and escape-prefix matching are charged by
their actual configured lists. Graphic lookup uses the current binding rows.
The factor pays for the fixed passes over each prefix and CSI substring. -/
def prefixWork (reg : Register) : Nat :=
  (reg.designations.map (fun d => d.octets.length + 1)).sum

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def stepBase (reg : Register) (st : State) : Nat :=
  50 * (st.graphics.length + reg.length + prefixWork reg + 1)

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def budget (reg : Register) : Nat :=
  50 * (reg.elements.length + reg.length + prefixWork reg + 1) + 10

theorem local_bound {reg : Register} {st : State} (within : st.Within reg.elements)
    (consumed : Nat) (positive : 0 < consumed) :
    stepBase reg st + 10 * consumed ≤ budget reg * consumed := by
  have rows := State.within_bound within
  have base : stepBase reg st ≤ 50 * (reg.elements.length + reg.length + prefixWork reg + 1) := by
    unfold stepBase
    omega
  have repeated := Nat.le_mul_of_pos_right
    (50 * (reg.elements.length + reg.length + prefixWork reg + 1)) positive
  unfold budget
  rw [Nat.add_mul]
  omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def work (reg : Register) (T : StringType) (area : SsArea) : Nat → State → List Nat → Nat
  | _, _, [] => 1
  | 0, _, _ :: _ => 1
  | fuel + 1, st, b :: rest =>
    match next reg T area st (b :: rest) with
    | none => stepBase reg st + 10 * ((b :: rest).length + 1)
    | some n =>
      stepBase reg st + 10 * ((b :: rest).length - n.rest.length) +
        work reg T area fuel n.state n.rest

theorem work_bound (reg : Register) (T : StringType) (area : SsArea) (fuel : Nat)
    (st : State) (input : List Nat) (within : st.Within reg.elements) :
    work reg T area fuel st input ≤ budget reg * (input.length + 1) := by
  induction fuel generalizing st input with
  | zero =>
    have positive : 1 ≤ budget reg := by unfold budget; omega
    cases input <;> simp only [work, List.length_nil, List.length_cons, Nat.zero_add, Nat.mul_one]
    · exact positive
    · exact Nat.le_trans positive (Nat.le_mul_of_pos_right _ (by omega))
  | succ fuel ih =>
    cases input with
    | nil =>
      have positive : 1 ≤ budget reg := by unfold budget; omega
      simpa only [work, List.length_nil, Nat.zero_add, Nat.mul_one] using positive
    | cons b rest =>
      simp only [work]
      cases selected : next reg T area st (b :: rest) with
      | none => exact local_bound within _ (by omega)
      | some n =>
        have consumes := next_consumes selected
        have head := local_bound within ((b :: rest).length - n.rest.length) (by omega)
        have tail := ih n.state n.rest (next_within selected within)
        change stepBase reg st + 10 * ((b :: rest).length - n.rest.length) +
          work reg T area fuel n.state n.rest ≤ budget reg * ((b :: rest).length + 1)
        rw [show (b :: rest).length + 1 =
          ((b :: rest).length - n.rest.length) + (n.rest.length + 1) by omega, Nat.mul_add]
        omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def readsWork (reg : Register) (T : StringType) (area : SsArea) (input : List Nat) : Nat :=
  input.length + 1 + work reg T area (input.length + 1) T.initial input

/-- Includes the initial length pass used to choose the reader's fuel.
This is list/scalar/callback traversal work, not time inside arbitrary
trusted callbacks or a machine-integer instruction count. -/
theorem reads_work_bound (reg : Register) (T : StringType) (area : SsArea) (input : List Nat) :
    readsWork reg T area input ≤ (budget reg + 1) * (input.length + 1) := by
  have visited := work_bound reg T area (input.length + 1) T.initial input (initial_within reg T)
  unfold readsWork
  rw [Nat.add_mul, Nat.one_mul]
  omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def Transition (reg : Register) (T : StringType) (area : SsArea) (input : List Nat)
    (output : Option (List Elem)) (cost : Nat) : Prop :=
  T.reads reg area input = output ∧ cost = readsWork reg T area input

theorem transition_bound {reg : Register} {T : StringType} {area : SsArea}
    {input : List Nat} {output : Option (List Elem)} {cost : Nat}
    (transition : Transition reg T area input output cost) :
    cost ≤ (budget reg + 1) * (input.length + 1) := by
  rw [transition.2]
  exact reads_work_bound reg T area input

#print axioms read_next
#print axioms reads_work_bound
#print axioms transition_bound

end Charsets.Iso2022.ReadWork

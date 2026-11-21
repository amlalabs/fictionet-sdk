import Charsets.Normalize

/-! Work of normalization's ordering and composition evaluators. The unit
is a list-cell visit or a scalar operation; a lookup in a published Unicode
table is a fixed operation here. The table traversals have fixed size and
can multiply this budget without dependence on the untrusted string.
The potential pays for copying a combining run when it is flushed. -/

namespace Charsets
namespace OrderingBuckets

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def putWork (c : Nat) : Buckets → Nat
  | [] => 1
  | (key, _) :: rest =>
    1 + if key < combiningClass c ∨ key = combiningClass c then 0 else putWork c rest

theorem putWork_bound (c : Nat) (buckets : Buckets) : putWork c buckets ≤ buckets.length + 1 := by
  induction buckets with
  | nil => exact Nat.le_refl _
  | cons bucket rest ih =>
    rcases bucket with ⟨key, chars⟩
    simp only [putWork, List.length_cons]
    split <;> omega

theorem insertOrdered_length (c : Nat) (chars : List Nat) :
    (insertOrdered c chars).length = chars.length + 1 := by
  induction chars with
  | nil => rfl
  | cons a rest ih => simp only [insertOrdered]; split <;> simp_all

theorem put_length {ceiling : Nat} {buckets : Buckets} (valid : Valid ceiling buckets)
    (c : Nat) (positive : 0 < combiningClass c) (bounded : combiningClass c ≤ ceiling) :
    (view (put c buckets)).length = (view buckets).length + 1 := by
  have same := put_view valid c positive bounded [] (by intro a rest h; cases h)
  simpa only [List.append_nil, insertOrdered_length] using congrArg List.length same

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def stepWork (st : State) (c : Nat) : Nat :=
  if combiningClass c = 0 then 2 * (view st.buckets).length + st.buckets.length + 10
  else putWork c st.buckets + 10

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def potential (st : State) : Nat := 2 * (view st.buckets).length

theorem step_amortized (st : State) (valid : st.Valid) (c : Nat) :
    stepWork st c + potential (step st c) ≤ potential st + 300 := by
  have bucketBound := valid.1.length_le
  by_cases starter : combiningClass c = 0
  · simp only [stepWork, step, starter, ↓reduceIte, potential, view,
      List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  · have size := put_length valid.1 c (by omega) (by have := combiningClass_lt c; omega)
    have visits := putWork_bound c st.buckets
    simp only [stepWork, step, starter, ↓reduceIte, potential, size]
    omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def runWork (st : State) : List Nat → Nat
  | [] => 0
  | c :: rest => stepWork st c + runWork (step st c) rest

theorem run_amortized (st : State) (valid : st.Valid) (chars : List Nat) :
    runWork st chars + potential (chars.foldl step st) ≤ 300 * chars.length + potential st := by
  induction chars generalizing st with
  | nil => simp [runWork]
  | cons c rest ih =>
    have head := step_amortized st valid c
    have tail := ih _ (step_agrees st valid c).2
    simp only [runWork, List.foldl_cons, List.length_cons] at *
    omega

theorem run_length (st : State) (valid : st.Valid) (chars : List Nat) :
    (chars.foldl step st).view.length = st.view.length + chars.length := by
  induction chars generalizing st with
  | nil => simp
  | cons c rest ih =>
    have next := step_agrees st valid c
    simp only [List.foldl_cons, List.length_cons]
    rw [ih _ next.2, next.1, insertOrdered_length]
    omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- Includes the final bucket flattening, append and reversal. -/
def work (chars : List Nat) : Nat :=
  let final := chars.foldl step {}
  runWork {} chars + potential final + final.view.length + 260

theorem work_bound (chars : List Nat) : work chars ≤ 301 * chars.length + 260 := by
  have valid : State.Valid {} := ⟨.nil _, by intro a rest h; cases h⟩
  have visits := run_amortized {} valid chars
  have size := run_length {} valid chars
  change runWork {} chars + potential (chars.foldl step {}) ≤ 300 * chars.length at visits
  rw [show ({} : State).view.length = 0 by rfl, Nat.zero_add] at size
  change runWork {} chars + potential (chars.foldl step {}) +
    (chars.foldl step {}).view.length + 260 ≤ 301 * chars.length + 260
  omega

end OrderingBuckets

namespace CompositionWork

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def potential (st : ComposingCached) : Nat := 2 * st.value.after.length

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def step (st : ComposingCached) (c : Nat) : Nat :=
  let combined := match st.value.starter with
    | some l => if st.blocking.blocks c then none else composePair l c
    | none => none
  match combined with
  | some _ => 20
  | none => if isStarter c then 2 * st.value.after.length + 20 else 20

theorem step_amortized (st : ComposingCached) (c : Nat) :
    step st c + potential (composeCachedStep st c) ≤ potential st + 22 := by
  cases hs : st.value.starter with
  | none =>
    cases hc : isStarter c <;> simp [step, potential, composeCachedStep, hs, hc] <;> omega
  | some last =>
    cases hb : st.blocking.blocks c with
    | true =>
      cases hc : isStarter c <;> simp [step, potential, composeCachedStep, hs, hb, hc] <;> omega
    | false =>
      cases hp : composePair last c with
      | some joined => simp [step, potential, composeCachedStep, hs, hb, hp]; omega
      | none =>
        cases hc : isStarter c <;> simp [step, potential, composeCachedStep, hs, hb, hp, hc] <;> omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def run (st : ComposingCached) : List Nat → Nat
  | [] => 0
  | c :: rest => step st c + run (composeCachedStep st c) rest

theorem run_amortized (st : ComposingCached) (chars : List Nat) :
    run st chars + potential (chars.foldl composeCachedStep st) ≤
      22 * chars.length + potential st := by
  induction chars generalizing st with
  | nil => simp [run]
  | cons c rest ih =>
    have head := step_amortized st c
    have tail := ih (composeCachedStep st c)
    simp only [run, List.foldl_cons, List.length_cons] at *
    omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def size (st : ComposingCached) : Nat :=
  st.value.before.length + st.value.starter.toList.length + st.value.after.length

theorem step_size (st : ComposingCached) (c : Nat) :
    size (composeCachedStep st c) ≤ size st + 1 := by
  simp only [composeCachedStep]
  split
  · simp only [size, Option.toList_some, List.length_cons, List.length_nil]; omega
  · split
    · simp only [size, List.length_append, Option.toList_some, List.length_cons, List.length_nil]
      omega
    · simp only [size, List.length_cons]; omega

theorem run_size (st : ComposingCached) (chars : List Nat) :
    size (chars.foldl composeCachedStep st) ≤ size st + chars.length := by
  induction chars generalizing st with
  | nil => simp
  | cons c rest ih =>
    have head := step_size st c
    have tail := ih (composeCachedStep st c)
    simp only [List.foldl_cons, List.length_cons]
    omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def initial : ComposingCached := ⟨⟨[], none, []⟩, {}⟩

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- The last reversal and append visit at most the retained characters
twice. A combining run is charged once when flushed, never per later mark. -/
def work (chars : List Nat) : Nat :=
  let final := chars.foldl composeCachedStep initial
  run initial chars + potential final + 2 * size final + 10

theorem work_bound (chars : List Nat) : work chars ≤ 24 * chars.length + 10 := by
  have visits := run_amortized initial chars
  have length := run_size initial chars
  change run initial chars + potential (chars.foldl composeCachedStep initial) ≤
    22 * chars.length at visits
  rw [show size initial = 0 by rfl, Nat.zero_add] at length
  change run initial chars + potential (chars.foldl composeCachedStep initial) +
    2 * size (chars.foldl composeCachedStep initial) + 10 ≤ 24 * chars.length + 10
  omega

end CompositionWork

namespace NormalizationWork

open Data

theorem decomposition_size (c : Nat) : (decomposeStep c).length ≤ 18 := by
  have table : decompositions.entries.all (fun row => row.2.2.length ≤ 18) = true := by
    decide +kernel
  unfold decomposeStep
  split
  · simp only [hangulDecompose]; split <;> simp
  · cases found : decompositions.find? c with
    | none => simp
    | some mapping => exact of_decide_eq_true (Paged.of_all table found)

theorem pass_length (chars : List Nat) :
    (chars.flatMap decomposeStep).length ≤ 18 * chars.length := by
  induction chars with
  | nil => simp
  | cons c rest ih =>
    have head := decomposition_size c
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem decompose_length (chars : List Nat) : (decompose chars).length ≤ 5832 * chars.length := by
  have first := pass_length chars
  have second := pass_length (chars.flatMap decomposeStep)
  have third := pass_length ((chars.flatMap decomposeStep).flatMap decomposeStep)
  unfold decompose
  omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def pass : List Nat → Nat
  | [] => 0
  | c :: rest => 20 + (decomposeStep c).length + pass rest

theorem pass_bound (chars : List Nat) : pass chars ≤ 38 * chars.length := by
  induction chars with
  | nil => exact Nat.le_refl _
  | cons c rest ih =>
    have head := decomposition_size c
    simp only [pass, List.length_cons]
    omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def decompose (chars : List Nat) : Nat :=
  pass chars + pass (chars.flatMap decomposeStep) +
    pass ((chars.flatMap decomposeStep).flatMap decomposeStep)

theorem decompose_bound (chars : List Nat) : decompose chars ≤ 13034 * chars.length := by
  have first := pass_bound chars
  have second := pass_bound (chars.flatMap decomposeStep)
  have third := pass_bound ((chars.flatMap decomposeStep).flatMap decomposeStep)
  have one := pass_length chars
  have two := pass_length (chars.flatMap decomposeStep)
  unfold decompose
  omega

theorem reorder_length (chars : List Nat) : (reorder chars).length = chars.length := by
  have length := OrderingBuckets.run_length {} ⟨.nil _, by intro a rest h; cases h⟩ chars
  simpa only [reorder, List.length_reverse, OrderingBuckets.State.view, OrderingBuckets.view,
    List.flatMap_nil, List.nil_append, List.length_nil, Nat.zero_add] using length

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def work (chars : List Nat) : Nat :=
  decompose chars + OrderingBuckets.work (Charsets.decompose chars) +
    CompositionWork.work (reorder (Charsets.decompose chars))

/-- Work of all three normalization phases is linear in input code points.
The constant includes three compatibility-decomposition passes; no limit on
the number of combining characters is introduced. -/
theorem work_bound (chars : List Nat) : work chars ≤ 1908434 * chars.length + 270 := by
  have decomposition := decompose_bound chars
  have expansion := decompose_length chars
  have ordering := OrderingBuckets.work_bound (Charsets.decompose chars)
  have composition := CompositionWork.work_bound (reorder (Charsets.decompose chars))
  rw [reorder_length] at composition
  unfold work
  omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- The cost-labelled execution retains exactly the RFC 4518/UAX #15
normalization value. Work is counted over this executable model. -/
def Transition (input output : List Nat) (cost : Nat) : Prop :=
  output = nfkc input ∧ cost = work input

theorem transition_bound {input output : List Nat} {cost : Nat}
    (transition : Transition input output cost) :
    output = composeReference (reorderReference (Charsets.decompose input)) ∧
      cost ≤ 1908434 * input.length + 270 := by
  rw [transition.1]
  constructor
  · simp only [nfkc, compose_eq_reference, reorder_eq_reference]
  · rw [transition.2]; exact work_bound input

end NormalizationWork

#print axioms reorder_eq_reference
#print axioms compose_eq_reference
#print axioms OrderingBuckets.work_bound
#print axioms CompositionWork.work_bound
#print axioms NormalizationWork.transition_bound

end Charsets

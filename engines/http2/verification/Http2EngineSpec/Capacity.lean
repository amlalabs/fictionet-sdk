import Http2EngineSpec
import Admission

namespace Http2Spec.Interface.Capacity

/-- RFC 9113 section 5.5: an empty extension frame is still queued work.
    The payload length cannot bound the number of pending frames. -/
def localFrame : Input := .extension 10 0 0 []

/-- The actual constructor's client state, including its initial SETTINGS. -/
def seed : State := {
  engine := Initial .client {}
  wire := [.frame (.settings false ((Entries .client {}).map protocolSetting))] }

theorem seed_initial : initial .client {} [] = some seed := by rfl

/-- A local producer need not wait for the transport to drain. -/
noncomputable def unguarded : Nat → State
  | 0 => seed
  | n + 1 => attempted {} (unguarded n) localFrame

theorem unguarded_engine (n : Nat) :
    (unguarded n).engine = seed.engine := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unguarded, attempted, baseAdvance, localFrame, ih, seed, Initial]

theorem unguarded_wire (n : Nat) : (unguarded n).wire.length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [unguarded, attempted, baseAdvance, localFrame, unguarded_engine, enqueue,
      seed, Initial, Lookup, Local, ih, Records.get]

/-- Finite calls under the former transition, from a genuine initial state. -/
inductive FormerSteps : State → Nat → State → Prop
  | nil (s : State) : FormerSteps s 0 s
  | snoc {s t : State} {n : Nat} : FormerSteps s n t →
      FormerSteps s (n + 1) (attempted {} t localFrame)

theorem unguarded_run (n : Nat) : FormerSteps seed n (unguarded n) := by
  induction n with
  | zero => exact .nil seed
  | succ n ih => exact .snoc ih

/-- No fixed queue bound holds for the former local admission policy.
    RFC 9113 sections 5.5 and 10.5 do not require accepting an unbounded
    number of commands from our own producer. -/
theorem unguarded_exceeds (bound : Nat) :
    bound < (unguarded (bound + 1)).wire.length := by
  rw [unguarded_wire]
  omega

/-- RFC 9113 section 10.5: every accepted local call fits the configured
    pending-output budget, including all mandatory effects of that call. -/
theorem accepted_bounded (options : Options) (s : State) (input : Input)
    (isLocal : input.localSubmission = true) (accepted : admitted options s input = true) :
    outputWork (advance options s input) ≤ s.outputLimit := by
  have fit : fits s (proposed options s input) = true := by
    exact admitted_fits options s input isLocal accepted
  simp only [advance, accepted, ↓reduceIte]
  have fit := fits_descriptors s (proposed options s input) fit
  simp only [descriptorsFit, Bool.and_eq_true, decide_eq_true_eq] at fit
  exact fit.1.1.1

/-- `advance` is the shared admission gate: HTTP/2's own `admitted` decides
whether the complete swept transition is kept. -/
theorem advance_eq_admit (options : Options) (s : State) (input : Input) :
    advance options s input =
      Admission.admit (admitted options s input) (sweep (proposed options s input)) s := rfl

/-- A busy call retains the whole original state; no wire error is sent. -/
theorem busy_unchanged (options : Options) (s : State) (input : Input)
    (busy : admitted options s input = false) : advance options s input = s :=
  (advance_eq_admit options s input).trans (Admission.admit_refused busy)

theorem attempted_limit (options : Options) (s : State) (input : Input) :
    (attempted options s input).outputLimit = s.outputLimit := by
  have base_limit (ch : Choice) (t : State) (i : Input) :
      (baseAdvance ch t i).outputLimit = t.outputLimit := rfl
  cases input <;>
    simp only [attempted, apply_ite State.outputLimit, Fail, base_limit, ite_self]

theorem proposed_limit (options : Options) (s : State) (input : Input) :
    (proposed options s input).outputLimit = s.outputLimit := by
  simp only [proposed]
  split
  · split <;> rfl
  · exact attempted_limit options s input

theorem advance_limit (options : Options) (s : State) (input : Input) :
    (advance options s input).outputLimit = s.outputLimit := by
  unfold advance
  split
  · exact proposed_limit options s input
  · rfl

/-- The bound is preserved by every local submission, accepted or busy. -/
theorem local_bounded (options : Options) (s : State) (input : Input)
    (isLocal : input.localSubmission = true) (bounded : outputWork s ≤ s.outputLimit) :
    outputWork (advance options s input) ≤ s.outputLimit := by
  rw [advance_eq_admit]
  refine Admission.admit_preserves (fun t => outputWork t ≤ s.outputLimit) bounded
    (fun accepted => ?_)
  have head := accepted_bounded options s input isLocal accepted
  rwa [advance_eq_admit, Admission.admit_of_fits accepted] at head

/-- A finite schedule of local producers, including one that never drains. -/
noncomputable def localRun : State → List (Options × Input) → State
  | s, [] => s
  | s, (options, input) :: rest => localRun (advance options s input) rest

/-- No finite schedule of local submissions can repeat the former growth. -/
theorem local_run_bounded (s : State) (calls : List (Options × Input))
    (bounded : outputWork s ≤ s.outputLimit)
    (locals : ∀ call ∈ calls, call.2.localSubmission = true) :
    outputWork (localRun s calls) ≤ s.outputLimit := by
  induction calls generalizing s with
  | nil => exact bounded
  | cons call rest ih =>
    obtain ⟨options, input⟩ := call
    rw [localRun]
    have head := local_bounded options s input (locals (options, input) (by simp)) bounded
    have head' : outputWork (advance options s input) ≤ (advance options s input).outputLimit := by
      simpa only [advance_limit] using head
    have tail := ih (advance options s input) head' (fun call hc => locals call (by simp [hc]))
    simpa only [advance_limit] using tail

/-- The constructor reserves its mandatory SETTINGS descriptor. -/
theorem initial_bounded (cfg : Config) (s : State) (started : cfg.start = some s) :
    outputWork s ≤ s.outputLimit := by
  unfold Config.start initial at started
  split at started
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    injection started with hs
    rw [← hs]
    change 1 ≤ cfg.queuedOutputLimit
    omega
  · cases started

/-- The interface reports busy explicitly and retains the same abstract state. -/
theorem engine_busy {σ : Type} (e : Engine σ) (h : Obligations e) (cfg : Config)
    (s : σ) (input : Input) (reachable : e.Reachable cfg s)
    (busy : (e.step s input).1 = false) : e.view (e.step s input).2 = e.view s := by
  obtain ⟨options, accepted, advanced⟩ := h.step cfg s input reachable
  rw [busy] at accepted
  rw [← advanced]
  exact busy_unchanged options (e.view s) input accepted

/-- An empty extension frame is accepted when its complete effects fit. -/
example :
    let s : State := { engine := { role := .client }, outputLimit := 1 }
    admitted {} s localFrame = true ∧
      (advance {} s localFrame).wire = [.frame (.unknown 10 0 0 [])] := by
  exact ⟨rfl, rfl⟩

/-- A budget unable to hold the mandatory preface is invalid setup. -/
example : initial .client {} [] (queuedOutputLimit := 0) = none := by rfl

/-- The next such call is busy, rather than repeating the former flood. -/
example :
    let s : State := {
      engine := { role := .client }
      outputLimit := 1
      wire := [.frame (.unknown 10 0 0 [])] }
    admitted {} s localFrame = false ∧ advance {} s localFrame = s := by
  exact ⟨rfl, rfl⟩

/-- Draining returns capacity to the local producer without losing output. -/
example :
    let s : State := {
      engine := { role := .client }
      outputLimit := 1
      wire := [.frame (.unknown 10 0 0 [])] }
    let drained := advance {} s .drainWire
    drained.wire = [] ∧ admitted {} drained localFrame = true := by
  exact ⟨rfl, rfl⟩

#print axioms unguarded_exceeds
#print axioms unguarded_run
#print axioms local_bounded
#print axioms local_run_bounded
#print axioms initial_bounded
#print axioms engine_busy

end Http2Spec.Interface.Capacity

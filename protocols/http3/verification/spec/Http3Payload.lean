import Http3Streaming

/-!
Incremental control payloads under RFC 9114 sections 7.1 and 7.2.

CANCEL_PUSH, GOAWAY, and MAX_PUSH_ID contain exactly one varint. SETTINGS is
a sequence of identifier/value pairs. PUSH_PROMISE begins with a push ID and
hands its remaining payload to QPACK. These readers retain one partial integer,
one setting identifier, and one result. Frame extent is enforced by FrameReader;
`finish` is called at that extent, not merely at a transport chunk boundary.
Stream-context, reserved-setting, and QPACK rules remain the engine's duty.
-/

namespace Http3Spec.Streaming.Payload

inductive Mode where
  | single
  | settings
  | prefix
  deriving DecidableEq, Repr

inductive Value where
  | scalar (number : Nat)
  | setting (parameter : Setting)
  deriving DecidableEq, Repr

structure State where
  mode : Mode
  header : Varint := .first
  identifier : Option Nat := none
  pending : Option Value := none
  done : Bool := false
  failed : Bool := false
  deriving DecidableEq, Repr

def start (mode : Mode) : State := { mode }

def complete (state : State) (number : Nat) : State :=
  match state.mode with
  | .single | .prefix => { state with header := .first, pending := some (.scalar number), done := true }
  | .settings =>
    match state.identifier with
    | none => { state with header := .first, identifier := some number }
    | some identifier =>
      { state with header := .first, identifier := none, pending := some (.setting ⟨identifier, number⟩) }

/-- A pending value blocks the caller's bytes. In single-value mode, extra
payload is a frame error even if its first integer was already delivered.
Prefix mode instead leaves that suffix for the field-section reader. -/
def feed (state : State) (input : Bytes) : State × Bytes :=
  if state.failed || state.pending.isSome then (state, input)
  else if state.done then
    if state.mode == .single && !input.isEmpty then ({ state with failed := true }, input)
    else (state, input)
  else match state.header.feed input with
    | .more next => ({ state with header := next }, [])
    | .value number rest => (complete state number, rest)

def State.take (state : State) : Option Value × State :=
  (state.pending, { state with pending := none })

inductive End where
  | blocked
  | complete
  | frameError
  deriving DecidableEq, Repr

def State.finish (state : State) : End × State :=
  if state.pending.isSome then (.blocked, state)
  else if state.failed then (.frameError, state)
  else
    let completed : Bool := match state.mode with
      | .single | .prefix => state.done
      | .settings => state.header == .first && state.identifier.isNone
    if completed then (.complete, { state with done := true })
    else (.frameError, { state with failed := true })

open State

def Value.Bounded : Value → Prop
  | .scalar number => number < 2 ^ 62
  | .setting parameter => parameter.id < 2 ^ 62 ∧ parameter.value < 2 ^ 62

def Bounded (state : State) : Prop :=
  state.header.Valid ∧
  (∀ number, state.identifier = some number → number < 2 ^ 62) ∧
  (∀ value, state.pending = some value → value.Bounded)

theorem start_bounded (mode : Mode) : Bounded (start mode) := by
  refine ⟨trivial, ?_, ?_⟩
  · intro number eq; cases eq
  · intro value eq; cases eq

theorem complete_bounded {state : State} (h : Bounded state) {number : Nat}
    (bound : number < 2 ^ 62) : Bounded (complete state number) := by
  unfold complete
  split
  · exact ⟨trivial, h.2.1, by intro value eq; cases eq; exact bound⟩
  · exact ⟨trivial, h.2.1, by intro value eq; cases eq; exact bound⟩
  · split
    · refine ⟨trivial, ?_, h.2.2⟩
      intro value eq; cases eq; exact bound
    · rename_i identifier same
      refine ⟨trivial, ?_, ?_⟩
      · intro value eq; cases eq
      · intro value eq
        cases eq
        exact ⟨h.2.1 identifier same, bound⟩

theorem feed_bounded {state : State} (h : Bounded state) (input : Bytes) :
    Bounded (feed state input).1 := by
  unfold feed
  split <;> try exact h
  split
  · split <;> exact h
  · cases fed : state.header.feed input with
    | more next => exact ⟨Varint.feed_valid h.1 fed, h.2⟩
    | value number rest => exact complete_bounded h (Varint.feed_bound h.1 fed)

theorem take_bounded {state : State} (h : Bounded state) : Bounded state.take.2 :=
  ⟨h.1, h.2.1, by intro value eq; cases eq⟩

theorem finish_bounded {state : State} (h : Bounded state) : Bounded state.finish.2 := by
  unfold finish
  split <;> try exact h
  split <;> try exact h
  split <;> (dsimp only; split <;> exact h)

theorem feed_source (state : State) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed state input).2 := by
  unfold feed
  split
  · exact ⟨[], rfl⟩
  · split
    · split <;> exact ⟨[], rfl⟩
    · have source := state.header.feed_suffix input
      cases fed : state.header.feed input with
      | more next => exact ⟨input, (List.append_nil input).symm⟩
      | value number rest => exact (show Wire.Varint.Result.Suffix input (.value number rest) from fed ▸ source)

theorem pending_retains (state : State) (input : Bytes) (h : state.pending.isSome = true) :
    feed state input = (state, input) := by simp [feed, h]

inductive Action where
  | feed (input : Bytes)
  | take
  | finish
  deriving DecidableEq, Repr

inductive Observation where
  | rest (input : Bytes)
  | value (value : Option Value)
  | endInput (value : End)
  deriving DecidableEq, Repr

def call (state : State) : Action → Observation × State
  | .feed input => let result := feed state input; (.rest result.2, result.1)
  | .take => let result := take state; (.value result.1, result.2)
  | .finish => let result := finish state; (.endInput result.1, result.2)

def run (state : State) : List Action → State
  | [] => state
  | action :: rest => run (call state action).2 rest

theorem call_bounded {state : State} (h : Bounded state) (action : Action) :
    Bounded (call state action).2 := by
  cases action with
  | feed input => exact feed_bounded h input
  | take => exact take_bounded h
  | finish => exact finish_bounded h

theorem run_bounded {state : State} (h : Bounded state) (actions : List Action) :
    Bounded (run state actions) := by
  induction actions generalizing state with
  | nil => exact h
  | cons action rest ih => exact ih (call_bounded h action)

theorem every_schedule (mode : Mode) (actions : List Action) : Bounded (run (start mode) actions) :=
  run_bounded (start_bounded mode) actions

theorem retained_bound {state : State} (h : Bounded state) : state.header.prefix.length ≤ 7 :=
  state.header.retained h.1

def reading (mode : Mode) (identifier : Option Nat) (header : Varint) : State :=
  { mode, identifier, header }

theorem element_more {mode : Mode} {identifier : Option Nat} {header next : Varint} {input : Bytes}
    (called : feed (reading mode identifier header) input = (reading mode identifier next, [])) :
    header.feed input = .more next := by
  cases mode <;> cases identifier <;> cases fed : header.feed input <;>
    simp [feed, reading, complete, fed] at called
  all_goals cases called; rfl

theorem element_value {mode : Mode} {identifier : Option Nat} {header : Varint}
    {input rest : Bytes} {number : Nat}
    (called : feed (reading mode identifier header) input =
      (complete (reading mode identifier header) number, rest)) :
    header.feed input = .value number rest := by
  cases mode <;> cases identifier <;> cases fed : header.feed input <;>
    simp [feed, reading, complete, fed] at called
  all_goals rcases called with ⟨rfl, rfl⟩; rfl

/-- Ghost accepted bytes are tied to actual payload calls. The last call
may also contain bytes of the next element; its returned suffix is preserved. -/
inductive ElementRun (mode : Mode) (identifier : Option Nat) : Varint → Bytes → Nat → Prop where
  | value {header input rest accepted number}
      (called : feed (reading mode identifier header) input =
        (complete (reading mode identifier header) number, rest))
      (source : input = accepted ++ rest) : ElementRun mode identifier header accepted number
  | more {header next input accepted number}
      (called : feed (reading mode identifier header) input = (reading mode identifier next, []))
      (later : ElementRun mode identifier next accepted number) :
      ElementRun mode identifier header (input ++ accepted) number

theorem ElementRun.meaning {mode : Mode} {identifier : Option Nat} {header : Varint}
    {accepted : Bytes} {number : Nat} (run : ElementRun mode identifier header accepted number)
    (valid : header.Valid) : decodeVarint (header.prefix ++ accepted) = some (number, []) := by
  induction run with
  | @value header input rest accepted number called source =>
    have meaning := header.feed_meaning input valid
    rw [element_value called] at meaning
    apply decodeVarint_prefix
    simpa only [Wire.Varint.Result.Meaning, source, List.append_assoc] using meaning
  | @more header next input accepted number called later ih =>
    have meaning := header.feed_meaning input valid
    rw [element_more called] at meaning
    have result := ih meaning.1
    simpa only [meaning.2.1, List.append_assoc] using result

theorem ElementRun.nonempty {mode : Mode} {identifier : Option Nat}
    {accepted : Bytes} {number : Nat} (run : ElementRun mode identifier .first accepted number) :
    accepted ≠ [] := by
  intro empty
  have meaning := run.meaning trivial
  rw [empty] at meaning
  cases meaning

theorem ElementRun.single {accepted : Bytes} {number : Nat}
    (run : ElementRun .single none .first accepted number) : exactlyOneVarint accepted = some number := by
  have meaning := run.meaning trivial
  simp only [Wire.Varint.Partial.prefix, List.nil_append] at meaning
  unfold exactlyOneVarint
  rw [meaning]

theorem ElementRun.prefix {accepted future : Bytes} {number : Nat}
    (run : ElementRun .prefix none .first accepted number) :
    decodeVarint (accepted ++ future) = some (number, future) := by
  have meaning := run.meaning trivial
  simp only [Wire.Varint.Partial.prefix, List.nil_append] at meaning
  simpa only [List.nil_append] using decodeVarint_append meaning future

inductive SettingsRun : Bytes → List Setting → Prop where
  | nil : SettingsRun [] []
  | pair {identifierBytes valueBytes rest identifier number parameters}
      (identifierRun : ElementRun .settings none .first identifierBytes identifier)
      (valueRun : ElementRun .settings (some identifier) .first valueBytes number)
      (later : SettingsRun rest parameters) :
      SettingsRun (identifierBytes ++ valueBytes ++ rest) (⟨identifier, number⟩ :: parameters)

theorem SettingsRun.count {bytes : Bytes} {parameters : List Setting}
    (run : SettingsRun bytes parameters) : parameters.length ≤ bytes.length := by
  induction run with
  | nil => simp
  | pair identifierRun valueRun later ih =>
    have positive := List.length_pos_iff.mpr identifierRun.nonempty
    simp only [List.length_cons, List.length_append]
    omega

theorem SettingsRun.meaning_aux {bytes : Bytes} {parameters : List Setting}
    (run : SettingsRun bytes parameters) (fuel : Nat) (enough : parameters.length ≤ fuel) :
    settingsParamsAux fuel bytes = (parameters, true) := by
  induction run generalizing fuel with
  | nil => cases fuel <;> rfl
  | @pair identifierBytes valueBytes rest identifier number parameters identifierRun valueRun later ih =>
    have idNonempty := identifierRun.nonempty
    have idMeaning := identifierRun.meaning trivial
    have valueMeaning := valueRun.meaning trivial
    simp only [Wire.Varint.Partial.prefix, List.nil_append] at idMeaning valueMeaning
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have restFuel : parameters.length ≤ fuel := by simpa using enough
      cases idEq : identifierBytes with
      | nil => exact False.elim (idNonempty idEq)
      | cons byte more =>
        simp only [idEq, List.cons_append] at idMeaning ⊢
        change (match decodeVarint ((byte :: more) ++ valueBytes ++ rest) with
          | none => ([], false)
          | some (id, remaining) => match decodeVarint remaining with
            | none => ([], false)
            | some (v, following) =>
              let result := settingsParamsAux fuel following
              ((⟨id, v⟩ : Setting) :: result.1, result.2)) = _
        simp only [List.append_assoc, decodeVarint_append idMeaning, List.nil_append,
          decodeVarint_append valueMeaning, ih fuel restFuel]

theorem SettingsRun.meaning {bytes : Bytes} {parameters : List Setting}
    (run : SettingsRun bytes parameters) : settingsParams bytes = (parameters, true) :=
  run.meaning_aux bytes.length run.count

theorem identifier_transfer (identifier : Nat) :
    complete (reading .settings none .first) identifier = reading .settings (some identifier) .first := rfl

theorem parameter_transfer (identifier number : Nat) :
    (complete (reading .settings (some identifier) .first) number).take =
      (some (.setting ⟨identifier, number⟩), start .settings) := rfl

theorem ElementRun.cancelPush {bytes : Bytes} {number : Nat}
    (run : ElementRun .single none .first bytes number) :
    checkPayload ⟨FrameType.cancelPush, bytes⟩ = { frame := some (.cancelPush number) } := by
  simp [checkPayload, FrameType.cancelPush, isReservedH2FrameType, FrameType.data,
    FrameType.headers, run.single]

theorem ElementRun.goaway {bytes : Bytes} {number : Nat}
    (run : ElementRun .single none .first bytes number) :
    checkPayload ⟨FrameType.goaway, bytes⟩ = { frame := some (.goaway number) } := by
  simp [checkPayload, FrameType.goaway, isReservedH2FrameType, FrameType.data,
    FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, run.single]

theorem ElementRun.maxPushId {bytes : Bytes} {number : Nat}
    (run : ElementRun .single none .first bytes number) :
    checkPayload ⟨FrameType.maxPushId, bytes⟩ = { frame := some (.maxPushId number) } := by
  simp [checkPayload, FrameType.maxPushId, isReservedH2FrameType, FrameType.data,
    FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise,
    FrameType.goaway, run.single]

theorem ElementRun.pushPromise {bytes fields : Bytes} {number : Nat}
    (run : ElementRun .prefix none .first bytes number) :
    checkPayload ⟨FrameType.pushPromise, bytes ++ fields⟩ = { frame := some (.pushPromise number fields) } := by
  simp [checkPayload, FrameType.pushPromise, isReservedH2FrameType, FrameType.data,
    FrameType.headers, FrameType.cancelPush, FrameType.settings, run.prefix]

theorem SettingsRun.payload {bytes : Bytes} {parameters : List Setting}
    (run : SettingsRun bytes parameters) :
    checkPayload ⟨FrameType.settings, bytes⟩ =
      { frame := some (.settings parameters),
        must := if parameters.any (fun s => isReservedH2Setting s.id) then [.conn .settingsError] else [],
        may := if hasDup (parameters.map (·.id)) then [.conn .settingsError] else [] } := by
  simp [checkPayload, FrameType.settings, isReservedH2FrameType, FrameType.data,
    FrameType.headers, FrameType.cancelPush, run.meaning]

structure Implementation (σ : Type) where
  start : Mode → σ
  call : σ → Action → Observation × σ
  view : σ → State

structure Obligations {σ : Type} (reader : Implementation σ) : Prop where
  start : ∀ mode, reader.view (reader.start mode) = start mode
  call : ∀ state action,
    let expected := call (reader.view state) action
    let actual := reader.call state action
    actual.1 = expected.1 ∧ reader.view actual.2 = expected.2

def reference : Implementation State := ⟨start, call, id⟩
theorem reference_meets : Obligations reference := ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

namespace Examples

theorem settingsRun : SettingsRun [1, 0x40, 0x25, 7, 1] [⟨1, 37⟩, ⟨7, 1⟩] :=
  .pair (identifier := 1) (number := 37) (identifierBytes := [1]) (valueBytes := [0x40, 0x25])
    (.value (input := [1, 0x40, 0x25, 7, 1]) (rest := [0x40, 0x25, 7, 1]) (by decide) rfl)
    (.more (input := [0x40]) (next := .tail 0x40 []) (by decide)
      (.value (input := [0x25, 7, 1]) (rest := [7, 1]) (by decide) rfl))
    (.pair (identifier := 7) (number := 1) (identifierBytes := [7]) (valueBytes := [1])
      (.value (input := [7, 1]) (rest := [1]) (by decide) rfl)
      (.value (input := [1]) (rest := []) (by decide) rfl) .nil)

example : settingsParams [1, 0x40, 0x25, 7, 1] = ([⟨1, 37⟩, ⟨7, 1⟩], true) := settingsRun.meaning
example : ¬ SettingsRun [1, 0x40] [⟨1, 0⟩] := by
  intro run
  have impossible := run.meaning
  contradiction

def identifier : State := (feed (start .settings) [1, 0x40]).1
def fragment : State := (feed identifier [0x40]).1
def parameter : State := (feed fragment [0x25, 7, 1]).1
example : parameter.pending = some (.setting ⟨1, 37⟩) ∧
    (feed fragment [0x25, 7, 1]).2 = [7, 1] := by decide
example : feed parameter [7, 1] = (parameter, [7, 1]) := by decide
example : parameter.finish.1 = .blocked := by decide
example : parameter.take.2.finish.1 = .complete := by decide
example : identifier.finish.1 = .frameError := by decide
example : fragment.finish.1 = .frameError := by decide

def scalar : State := (feed (start .single) [0]).1
example : scalar.take.2.finish.1 = .complete := by decide
example : (feed scalar.take.2 [0]).1.finish.1 = .frameError := by decide
example : (start .single).finish.1 = .frameError := by decide
example : (start .settings).finish.1 = .complete := by decide
example : feed (feed (start .prefix) [3, 0, 0]).1.take.2 [0, 0] =
    ((feed (start .prefix) [3]).1.take.2, [0, 0]) := by decide

end Examples

#print axioms every_schedule
#print axioms retained_bound
#print axioms feed_source
#print axioms reference_meets
#print axioms ElementRun.meaning
#print axioms ElementRun.single
#print axioms SettingsRun.meaning
#print axioms SettingsRun.payload
#print axioms Examples.settingsRun

end Http3Spec.Streaming.Payload

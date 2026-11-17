import Http3EngineSpec.PushMethodRefinement
import Http3EngineSpec.ReceivingGrammar

namespace Http3Engine.Refinement

open Classical

/-- Retained response declarations came from the receiving grammar. A live
trailer phase has already checked the complete body length. Non-message
streams cannot acquire response declarations. These are concrete row facts,
not a claim that the next protocol transition is permitted. -/
structure ReceivingCertificate (kind : Kind) (receiving : Message) (method : Option Bytes)
    (receivingOpen tunnel : Bool) : Prop where
  response : ∀ status, receiving.status = some status →
    ReceivingResponseFields method receiving.fields status
  message : receiving.status ≠ none → kind = .request ∨ ∃ push, kind = .push push
  started : receiving.status ≠ none → receiving.phase ≠ .initial
  ended : receivingOpen = true → receiving.phase = .trailers → receiving.status ≠ none →
    (tunnel = false ∧ Http3Spec.definedWithContent
      (if receiving.status = none then .request else .response) method receiving.status ≠ some false) →
    receiving.length = none ∨ receiving.length = some receiving.content
  tunnelKind : tunnel = true → kind = .request
  active : receivingOpen = true → receiving.status ≠ none →
    receiving.phase = .body ∨ receiving.phase = .trailers
  fresh : receiving.phase = .initial → receiving = {}

abbrev CheckedReceiving (row : Stream) : Prop :=
  ReceivingCertificate row.kind row.receiving (values row.requestFields ":method").head?
    row.receivingOpen row.tunnel

theorem empty_checked_receiving (row : Stream) (empty : row.receiving = {})
    (tunnelKind : row.tunnel = true → row.kind = .request := by simp) : CheckedReceiving row := by
  constructor <;> first | exact tunnelKind | simp [empty]

theorem CheckedReceiving.no_response (row : Stream) (absent : row.receiving.status = none)
    (tunnelKind : row.tunnel = true → row.kind = .request := by simp)
    (fresh : row.receiving.phase = .initial → row.receiving = {} := by simp) :
    CheckedReceiving row := by
  constructor <;> first | exact tunnelKind | exact fresh | simp [absent]

theorem CheckedReceiving.keep {old : Stream} (valid : CheckedReceiving old) (next : Stream)
    (received : next.receiving = old.receiving) (kind : next.kind = old.kind)
    (method : (values next.requestFields ":method").head? = (values old.requestFields ":method").head?)
    (openHalf : next.receivingOpen = true → old.receivingOpen = true)
    (tunnel : next.tunnel = false → old.tunnel = false)
    (tunnelKind : next.tunnel = true → next.kind = .request) : CheckedReceiving next := by
  constructor
  · simpa only [received, method] using valid.response
  · simpa only [received, kind] using valid.message
  · simpa only [received] using valid.started
  · intro opened ended known
    have checked := valid.ended (openHalf opened) (received ▸ ended) (received ▸ known)
    intro applies
    have previous : LengthApplies old old.receiving := by
      refine ⟨tunnel applies.1, ?_⟩
      simpa only [received, method] using applies.2
    simpa only [received] using checked previous
  · exact tunnelKind
  · simpa only [received] using fun live known => valid.active (openHalf live) known
  · simpa only [received] using valid.fresh

theorem CheckedReceiving.closed {old : Stream} (valid : CheckedReceiving old) (next : Stream)
    (fields : next.receiving.fields = old.receiving.fields)
    (status : next.receiving.status = old.receiving.status) (kind : next.kind = old.kind)
    (method : (values next.requestFields ":method").head? = (values old.requestFields ":method").head?)
    (started : next.receiving.status ≠ none → next.receiving.phase ≠ .initial)
    (closed : next.receivingOpen = false)
    (tunnelKind : next.tunnel = true → next.kind = .request)
    (fresh : next.receiving.phase = .initial → next.receiving = {}) : CheckedReceiving next := by
  constructor
  · simpa only [fields, status, method] using valid.response
  · simpa only [status, kind] using valid.message
  · exact started
  · simp [closed]
  · exact tunnelKind
  · simp [closed]
  · exact fresh

/-- Learning an unknown request method cannot make a previously accepted
response declaration malformed: with an unknown method the engine has
already rejected both mandatory and optional declaration errors. -/
theorem received_length_reveal {old next : Option Bytes} {fields : List FieldLine} {status : Nat}
    (reveal : old = none ∨ old = next)
    (accepted : ReceivedFieldLength .response old (some status) fields) :
    ReceivedFieldLength .response next (some status) fields := by
  rcases reveal with rfl | rfl
  · unfold ReceivedFieldLength Http3Spec.definedWithContent at accepted ⊢
    by_cases noContent : (status < 200 || status == 204 || status == 304) = true
    · simpa only [noContent, ite_true] using accepted
    · simp only [noContent, Bool.false_eq_true, ite_false] at accepted ⊢
      cases declared : HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fields) <;>
        simp only [declared, Http3Spec.contentLengthRule] at accepted
      all_goals try { contradiction }
      all_goals cases next <;> simp only [Http3Spec.contentLengthRule]
      all_goals first | trivial | (split <;> trivial)
  · exact accepted

theorem response_fields_reveal {old next : Option Bytes} {fields : List FieldLine} {status : Nat}
    (reveal : old = none ∨ old = next) (accepted : ReceivingResponseFields old fields status) :
    ReceivingResponseFields next fields status :=
  ⟨accepted.1, accepted.2.1, accepted.2.2.1, received_length_reveal reveal accepted.2.2.2⟩

theorem length_applies_reveal (old next : Stream)
    (received : next.receiving = old.receiving) (tunnel : next.tunnel = old.tunnel)
    (reveal : (values old.requestFields ":method").head? = none ∨
      (values old.requestFields ":method").head? = (values next.requestFields ":method").head?) :
    LengthApplies next next.receiving → LengthApplies old old.receiving := by
  intro applies
  refine ⟨tunnel ▸ applies.1, ?_⟩
  rcases reveal with unknown | same
  · rw [unknown]
    have checked := applies.2
    rw [received] at checked
    cases status : old.receiving.status with
    | none => simp [Http3Spec.definedWithContent]
    | some status =>
      simp only [status, reduceCtorEq, ite_false, Http3Spec.definedWithContent] at checked
      simp only [reduceCtorEq, ite_false, Http3Spec.definedWithContent]
      split_ifs at checked ⊢ <;> simp_all
  · simpa only [received, same] using applies.2

theorem CheckedReceiving.reveal {old : Stream} (valid : CheckedReceiving old) (next : Stream)
    (received : next.receiving = old.receiving) (kind : next.kind = old.kind)
    (tunnel : next.tunnel = old.tunnel) (opened : next.receivingOpen = old.receivingOpen)
    (method : (values old.requestFields ":method").head? = none ∨
      (values old.requestFields ":method").head? = (values next.requestFields ":method").head?) :
    CheckedReceiving next := by
  constructor
  · intro status found
    simpa only [received] using response_fields_reveal method (valid.response status (received ▸ found))
  · simpa only [received, kind] using valid.message
  · simpa only [received] using valid.started
  · intro live ended known applies
    have prior := valid.ended (opened ▸ live) (received ▸ ended) (received ▸ known)
      (length_applies_reveal old next received tunnel method applies)
    simpa only [received] using prior
  · simpa only [tunnel, kind] using valid.tunnelKind
  · simpa only [received, opened] using valid.active
  · simpa only [received] using valid.fresh

theorem CheckedReceiving.shut {row : Stream} (valid : CheckedReceiving row) :
    CheckedReceiving { row with receivingOpen := false } :=
  valid.keep _ rfl rfl rfl (by simp) (fun same => same)
    valid.tunnelKind

theorem CheckedReceiving.data {row : Stream} (valid : CheckedReceiving row)
    (body : row.receiving.phase = .body) (amount : Nat) :
    CheckedReceiving { row with receiving := { row.receiving with content := amount } } := by
  constructor
  · exact valid.response
  · exact valid.message
  · exact valid.started
  · simp [body]
  · exact valid.tunnelKind
  · simp [body]
  · simp [body]

theorem CheckedReceiving.headers (row : Stream) (fields : List FieldLine) (status : Nat) (tunnel : Bool)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (accepted : ReceivingResponseFields (values row.requestFields ":method").head? fields status)
    (tunnelKind : tunnel = true → row.kind = .request) :
    CheckedReceiving { row with
      receiving := { phase := .body, fields := fields, length := contentLength fields, status := some status }
      tunnel := tunnel } := by
  constructor
  · intro other same
    cases same
    exact accepted
  · exact fun _ => message
  · simp
  · simp
  · exact tunnelKind
  · simp
  · simp

theorem CheckedReceiving.trailers {row : Stream} (valid : CheckedReceiving row)
    (complete : LengthComplete row row.receiving) :
    CheckedReceiving { row with receiving := { row.receiving with phase := .trailers } } := by
  constructor
  · exact valid.response
  · exact valid.message
  · simp
  · intro _ _ _
    exact complete
  · exact valid.tunnelKind
  · simp
  · simp

theorem CheckedReceiving.finish {row : Stream} (valid : CheckedReceiving row) :
    CheckedReceiving { row with
      receivingOpen := false
      receiving := { row.receiving with phase := .finished, complete := true } } := by
  constructor
  · exact valid.response
  · exact valid.message
  · simp
  · simp
  · exact valid.tunnelKind
  · simp
  · simp

theorem CheckedReceiving.reset {row : Stream} (valid : CheckedReceiving row) :
    CheckedReceiving { row with
      receivingOpen := false
      pending := []
      receiving := if row.receiving.complete then row.receiving else { row.receiving with phase := .abandoned } } := by
  split
  · exact valid.shut
  · constructor
    · exact valid.response
    · exact valid.message
    · simp
    · simp
    · exact valid.tunnelKind
    · simp
    · simp

theorem values_of_same_pairs (old next : List FieldLine)
    (same : old.map (fun field => (field.name, field.value)) =
      next.map (fun field => (field.name, field.value))) (key : String) :
    values old key = values next key := by
  have projected := congrArg
    (fun pairs : List (Bytes × Bytes) => (pairs.filter (fun pair => pair.1 == ascii key)).map Prod.snd) same
  simpa only [List.filter_map, List.map_map, Function.comp_def, values] using projected

theorem PushContext.linked_method_reveal {c : Config} {state : Connection}
    (context : PushContext c state) (client : c.role = .client)
    (push id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool)
    (linked : ((state.pushes push).getD { firstSeen := state.now }).stream = some id)
    (found : state.streams id = some row)
    (same : ¬ ∃ old, ((state.pushes push).getD { firstSeen := state.now }).fields = some old ∧
      old.map (fun field => (field.name, field.value)) ≠ raw.map (fun field => (field.name, field.value))) :
    (values row.requestFields ":method").head? = none ∨
      (values row.requestFields ":method").head? =
        (values (if repair then repairFields (normalize raw) else normalize raw) ":method").head? := by
  cases present : state.pushes push with
  | none => simp [present] at linked
  | some promise =>
    simp only [present, Option.getD_some] at linked same
    have pushed := (context.reference client present linked).2 row found
    obtain ⟨previous, previousFound, _, prepared⟩ := (context.row found).2.1 client push pushed
    rw [present] at previousFound
    cases previousFound
    rw [prepared]
    have beforeMethod := method_preparation (promise.fields.getD []) promise.repaired
    change values (preparedPromise promise) ":method" = values (promise.fields.getD []) ":method" at beforeMethod
    rw [beforeMethod]
    cases fields : promise.fields with
    | none => exact Or.inl (by simp [values])
    | some old =>
      have pairs : old.map (fun field => (field.name, field.value)) =
          raw.map (fun field => (field.name, field.value)) := by
        by_contra different
        exact same ⟨old, fields, different⟩
      exact Or.inr (by simp only [Option.getD_some,
        values_of_same_pairs old raw pairs ":method", method_preparation])

def ResponseState (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → CheckedReceiving row

theorem initial_response_state (c : Config) (n : Negotiated) : ResponseState (initial c n) := by
  simp [ResponseState, initial]

theorem absent_content_rule (defined : Option Bool) :
    (Http3Spec.contentLengthRule defined .absent).2 = (none, false) := by
  cases defined with
  | none => rfl
  | some value => cases value <;> rfl

/-- Before the final initial section, the actual receive cache is empty;
the retained request method and rejected-request context still apply. -/
theorem checked_initial_meaning {row : Stream} (checked : CheckedReceiving row)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false) (interim : Bool) :
    receivingMeaning row interim = initialMessageMeaning row interim := by
  have emptyLength : Http3Spec.contentLengthOf (protocolFields []) = .absent := by decide +kernel
  simp only [receivingMeaning, checked.fresh initial, emptyLength, absent_content_rule,
    initialMessageMeaning, notTunnel]
  rfl

#print axioms received_length_reveal
#print axioms length_applies_reveal
#print axioms CheckedReceiving.reveal
#print axioms PushContext.linked_method_reveal
#print axioms checked_initial_meaning

end Http3Engine.Refinement

import Http3EngineSpec.PushPreparation
import Http3EngineSpec.ReceivingRequests

namespace Http3Engine.Refinement

def pushDeclaration (state : Connection) (push : Nat) : Option (Option (List FieldLine) × Bool) :=
  (state.pushes push).map fun previous => (previous.fields, previous.repaired)

theorem declaration_emit (state : Connection) (lower : List Lower) (upper : List Upper) (push : Nat) :
    pushDeclaration (emit state lower upper) push = pushDeclaration state push := rfl

theorem declaration_putStream (state : Connection) (id : Nat) (row : Stream) (push : Nat) :
    pushDeclaration (putStream state id row) push = pushDeclaration state push := rfl

theorem declaration_abandon (c : Config) (state : Connection) (id push : Nat) :
    pushDeclaration (abandon c state id) push = pushDeclaration state push := by
  unfold abandon
  repeat' split
  all_goals rfl

theorem declaration_putPush_same (state : Connection) (id : Nat) (old next : Push)
    (found : state.pushes id = some old)
    (same : (next.fields, next.repaired) = (old.fields, old.repaired)) (push : Nat) :
    pushDeclaration (putPush state id next) push = pushDeclaration state push := by
  by_cases equal : push = id
  · subst push
    simpa [pushDeclaration, putPush, found] using congrArg some same
  · simp [pushDeclaration, putPush, equal]

theorem declaration_cancelStream (c : Config) (state : Connection) (id : Nat) (error : Error)
    (known : Bool) (push : Nat) :
    pushDeclaration (cancelStream c state id error known) push = pushDeclaration state push := by
  classical
  unfold cancelStream
  split
  · rfl
  · rename_i row _
    dsimp only
    rw [declaration_emit]
    split
    · split
      · rw [declaration_abandon, declaration_putStream]
      · rename_i previous found
        rw [declaration_putPush_same _ _ previous { previous with cancelled := true } found rfl,
          declaration_abandon, declaration_putStream]
    all_goals rw [declaration_abandon, declaration_putStream]

theorem declaration_emitControl (state : Connection) (frame : Frame) (push : Nat) :
    pushDeclaration (emitControl state frame) push = pushDeclaration state push := by
  unfold emitControl
  split <;> rfl

/-- A non-discarded, matching, well-formed promise retains its raw fields
and exact receiver recovery choice, including when the HTTP owner refuses it. -/
theorem promiseFields_declaration (c : Config) (state : Connection) (parent push : Nat)
    (raw : List FieldLine) (recover : Bool)
    (notDiscarded : ¬ (c.role = .client ∧ DiscardedPush state push))
    (matching : ∀ old, ((state.pushes push).getD { firstSeen := state.now }).fields = some old →
      old.map (fun field => (field.name, field.value)) = raw.map (fun field => (field.name, field.value)))
    (size : ∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum)
    (grammar : ReceivingRequestFields
      (if recover then repairFields (normalize raw) else normalize raw) c.http.mandatoryAuthority) :
    pushDeclaration (promiseFields c state parent push raw recover) push = some (some raw, recover) := by
  classical
  have equal : ¬ ∃ old, ((state.pushes push).getD { firstSeen := state.now }).fields = some old ∧
      old.map (fun field => (field.name, field.value)) ≠ raw.map (fun field => (field.name, field.value)) := by
    rintro ⟨old, found, unequal⟩
    exact unequal (matching old found)
  have fits : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw := by
    rintro ⟨maximum, setting, large⟩
    exact (Nat.not_lt_of_ge (size maximum setting)) large
  simp only [promiseFields, notDiscarded, equal, fits, grammar, not_true_eq_false, ite_false]
  repeat' first
    | rw [declaration_emit]
    | rw [declaration_emitControl]
    | rw [declaration_cancelStream]
    | rw [declaration_putStream]
    | split
  all_goals simp [pushDeclaration, putPush]

theorem promise_grammar_error (fields : List FieldLine) (mandatory : Bytes → Prop)
    (rejected : ¬ ReceivingRequestFields fields mandatory) :
    let verdict := Http3Spec.headerSection .request {} (protocolFields fields)
      (fun scheme => @decide (mandatory scheme) (Classical.propDecidable _))
    Http3Spec.msgErr ∈ verdict.1 ++ verdict.2.1 := by
  exact request_rejection_protocol { kind := .request, isLocal := false } false fields mandatory rejected

theorem promiseFields_malformed (c : Config) (state : Connection) (parent push : Nat)
    (raw : List FieldLine) (recover : Bool)
    (notDiscarded : ¬ (c.role = .client ∧ DiscardedPush state push))
    (matching : ¬ ∃ old, ((state.pushes push).getD { firstSeen := state.now }).fields = some old ∧
      old.map (fun field => (field.name, field.value)) ≠ raw.map (fun field => (field.name, field.value)))
    (size : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw)
    (rejected : ¬ ReceivingRequestFields
      (if recover then repairFields (normalize raw) else normalize raw) c.http.mandatoryAuthority) :
    let fields := if recover then repairFields (normalize raw) else normalize raw
    let verdict := Http3Spec.headerSection .request {} (protocolFields fields)
      (fun scheme => @decide (c.http.mandatoryAuthority scheme) (Classical.propDecidable _))
    promiseFields c state parent push raw recover = cancelStream c state parent .message ∧
      Http3Spec.msgErr ∈ verdict.1 ++ verdict.2.1 := by
  refine ⟨?_, promise_grammar_error _ _ rejected⟩
  simp [promiseFields, notDiscarded, matching, size, rejected]

/-- CONNECT has no request content. Its ignored length declaration does
not turn the containing response into a malformed message. -/
def ignoredLengthPromise : List FieldLine :=
  [⟨ascii ":method", ascii "CONNECT", false⟩,
   ⟨ascii ":authority", ascii "example.test:443", false⟩,
   ⟨ascii "content-length", ascii "invalid", false⟩]

theorem connect_promise_length_ignored (mandatory : Bytes → Prop) :
    ReceivingRequestFields ignoredLengthPromise mandatory := by
  unfold ReceivingRequestFields
  refine ⟨?_, ?_, ?_⟩
  · unfold ReceivingFields
    decide +kernel
  · have method : HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields ignoredLengthPromise)
        (HttpSemantics.ascii ":method") = [HttpSemantics.ascii "CONNECT"] := by decide +kernel
    unfold HttpSemantics.requestPseudo
    simp only [method, beq_self_eq_true, ite_true]
    decide +kernel
  · unfold ReceivedFieldLength
    decide +kernel

theorem connect_promise_not_pushable (c : Config) :
    ¬ PushRequest c ignoredLengthPromise := by
  intro accepted
  have invalid : HttpSemantics.contentLength .http3
      (Http3Spec.Fields.projectFields ignoredLengthPromise) = .invalid := by decide +kernel
  have required := accepted.1.1.2.2 rfl
  simp [invalid] at required

theorem connect_promise_retained (c : Config) (state : Connection) (parent push : Nat)
    (notDiscarded : ¬ (c.role = .client ∧ DiscardedPush state push))
    (fresh : state.pushes push = none)
    (size : ∀ maximum, (settingsValues c.localSettings).fields = some maximum →
      fieldSize ignoredLengthPromise ≤ maximum) :
    pushDeclaration (promiseFields c state parent push ignoredLengthPromise false) push =
      some (some ignoredLengthPromise, false) := by
  apply promiseFields_declaration c state parent push ignoredLengthPromise false notDiscarded
  · simp [fresh]
  · exact size
  · have normalized : normalize ignoredLengthPromise = ignoredLengthPromise := by decide +kernel
    simpa only [Bool.false_eq_true, ite_false, normalized] using
      connect_promise_length_ignored c.http.mandatoryAuthority

theorem connect_promise_does_not_cancel_parent (c : Config) (state : Connection) (parent push : Nat)
    (notDiscarded : ¬ (c.role = .client ∧ DiscardedPush state push))
    (fresh : state.pushes push = none)
    (size : ∀ maximum, (settingsValues c.localSettings).fields = some maximum →
      fieldSize ignoredLengthPromise ≤ maximum) :
    promiseFields c state parent push ignoredLengthPromise false ≠
      cancelStream c state parent .message := by
  intro equal
  have retained := connect_promise_retained c state parent push notDiscarded fresh size
  rw [equal, declaration_cancelStream] at retained
  simp [pushDeclaration, fresh] at retained

#print axioms declaration_cancelStream
#print axioms promiseFields_declaration
#print axioms promise_grammar_error
#print axioms promiseFields_malformed
#print axioms connect_promise_length_ignored
#print axioms connect_promise_not_pushable
#print axioms connect_promise_retained
#print axioms connect_promise_does_not_cancel_parent

end Http3Engine.Refinement

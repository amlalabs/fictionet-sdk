import Http3EngineSpec.ResponseRun
import Http3EngineSpec.ReceivingFinish

namespace Http3Engine.Refinement

def refreshedPush (promises : List (Nat × Http3Spec.FieldList)) (push : Nat)
    (message : Http3Spec.MsgState) : Http3Spec.StreamState :=
  let method := Http3Spec.promisedMethod promises push
  match method, message.finalFields with
  | some _, some fields =>
    let (_, length, strict) := Http3Spec.contentLengthRule
      (Http3Spec.definedWithContent .push method (Http3Spec.statusOf fields))
      (Http3Spec.contentLengthOf fields)
    .push push { message with method := method, contentLength := length, clStrict := strict }
  | some _, none => .push push { message with method := method }
  | _, _ => .push push message

/-- ProtocolState's late-promise refresh has exactly the engine's actual
retained message meaning. Both the method and status are derived from the
accepted fields, not supplied as a protocol-state consistency premise. -/
theorem checked_push_refresh (row : Stream) (interim : Bool)
    (promises : List (Nat × Http3Spec.FieldList)) (push : Nat)
    (checked : CheckedReceiving row)
    (method : Http3Spec.promisedMethod promises push = (receivingMeaning row interim).method) :
    refreshedPush promises push (receivingMeaning row interim) =
      .push push (receivingMeaning row interim) := by
  unfold refreshedPush
  rw [method]
  cases statusFound : row.receiving.status with
  | none =>
    cases method : (values row.requestFields ":method").head? <;>
      simp [receivingMeaning, statusFound, method]
  | some status =>
    have parsed := receiving_response_status_protocol (checked.response status statusFound)
    cases method : (values row.requestFields ":method").head? <;>
      simp [receivingMeaning, statusFound, method, parsed, Http3Spec.definedWithContent]

theorem run_push_refresh {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (interim : Bool) :
    refreshedPush (promiseSnapshot c state).promised push (receivingMeaning row interim) =
      .push push (receivingMeaning row interim) :=
  checked_push_refresh row interim _ push (run_checked_receiving execution id row found)
    (run_push_method configuration execution client found kind interim).symm

theorem checked_push_not_tunnel {row : Stream} (checked : CheckedReceiving row)
    {push : Nat} (kind : row.kind = .push push) : row.tunnel = false := by
  apply Bool.eq_false_iff.mpr
  intro tunnel
  have request := checked.tunnelKind tunnel
  simp [kind] at request

theorem checked_live_response_phase {row : Stream} (checked : CheckedReceiving row)
    (live : row.receivingOpen = true) (known : row.receiving.status ≠ none) (interim : Bool) :
    (receivingMeaning row interim).phase = .trailers → row.receiving.phase = .trailers := by
  rcases checked.active live known with body | trailers
  · simp [receivingMeaning, body]
  · exact fun _ => trailers

theorem deferred_no_must (promises : List (Nat × Http3Spec.FieldList)) (push : Nat)
    (message : Http3Spec.MsgState) (ended : Bool) (method : Bytes) (fields : Http3Spec.FieldList)
    (knownMethod : Http3Spec.promisedMethod promises push = some method)
    (knownFields : message.finalFields = some fields)
    (clean : (Http3Spec.contentLengthRule
      (Http3Spec.definedWithContent .push (some method) (Http3Spec.statusOf fields))
      (Http3Spec.contentLengthOf fields)).1.must = false)
    (refresh :
      let rule := Http3Spec.contentLengthRule
        (Http3Spec.definedWithContent .push (some method) (Http3Spec.statusOf fields))
        (Http3Spec.contentLengthOf fields)
      { message with method := some method, contentLength := rule.2.1, clStrict := rule.2.2 } = message)
    (endClean : ended = true ∨ message.phase = .trailers → (Http3Spec.endOfMessage message).1 = []) :
    (Http3Spec.deferredPushCheck promises ⟨push, message, ended⟩).1 = [] := by
  simp only [Http3Spec.deferredPushCheck, knownMethod, knownFields]
  simp only [knownFields] at refresh
  simp only [refresh, clean, Http3Spec.errIf, Bool.false_eq_true, ite_false, List.nil_append]
  split
  · rename_i finished
    apply endClean
    simpa only [Bool.or_eq_true, beq_iff_eq] using finished
  · rfl

/-- Rechecking a live pushed response with the same promised method adds
no mandatory declaration error. A trailer or clean FIN uses the concrete
length check that the engine has already performed. -/
theorem checked_push_deferred (row : Stream) (interim : Bool)
    (promises : List (Nat × Http3Spec.FieldList)) (push : Nat) (ended : Bool)
    (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push)
    (method : Http3Spec.promisedMethod promises push = (receivingMeaning row interim).method)
    (finished : ended = true → LengthComplete row row.receiving) :
    (Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning row interim, ended⟩).1 = [] := by
  have notTunnel := checked_push_not_tunnel checked kind
  cases statusFound : row.receiving.status with
  | none => simp [Http3Spec.deferredPushCheck, method, receivingMeaning, statusFound]
  | some status =>
    have accepted := checked.response status statusFound
    have parsed := receiving_response_status_protocol accepted
    have validLength := accepted.2.2.2
    cases knownMethod : (values row.requestFields ":method").head? with
    | none => simp [Http3Spec.deferredPushCheck, method, receivingMeaning, statusFound, knownMethod]
    | some value =>
      have declarationClean :
          (Http3Spec.contentLengthRule
            (Http3Spec.definedWithContent .push (some value) (some status))
            (Http3Spec.contentLengthOf (protocolFields row.receiving.fields))).1.must = false := by
        simpa only [ReceivedFieldLength, knownMethod, Http3Spec.contentLengthOf, protocolFields_semantics,
          Http3Spec.definedWithContent] using validLength.1
      have endedClean (isEnded : ended = true ∨ (receivingMeaning row interim).phase = .trailers) :
          Http3Spec.endOfMessage (receivingMeaning row interim) = ([], []) := by
        apply (length_complete_meaning row interim declaration notTunnel).mp
        rcases isEnded with complete | trailers
        · exact finished complete
        · exact checked.ended live (checked_live_response_phase checked live (by simp [statusFound]) interim trailers)
            (by simp [statusFound])
      apply deferred_no_must promises push (receivingMeaning row interim) ended value
        (protocolFields row.receiving.fields)
      · simpa only [receivingMeaning, knownMethod] using method
      · simp [receivingMeaning, statusFound]
      · simpa only [parsed] using declarationClean
      · simp [receivingMeaning, statusFound, knownMethod, parsed, Http3Spec.definedWithContent]
      · intro finishing
        exact congrArg Prod.fst (endedClean finishing)

theorem run_live_push_deferred {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (live : row.receivingOpen = true) (interim : Bool) :
    (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
      ⟨push, receivingMeaning row interim, false⟩).1 = [] :=
  checked_push_deferred row interim _ push false (run_checked_receiving execution id row found)
    (run_received_declaration execution id row found) live kind
    (run_push_method configuration execution client found kind interim).symm
    (by simp)

#print axioms checked_push_refresh
#print axioms run_push_refresh
#print axioms checked_push_deferred
#print axioms run_live_push_deferred

end Http3Engine.Refinement

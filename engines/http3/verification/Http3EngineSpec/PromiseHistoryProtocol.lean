import Http3EngineSpec.PromiseHistory
import Http3EngineSpec.PromiseProtocolRules

namespace Http3Engine.Refinement

theorem promise_history_push_must (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool) (bounded : VarInt push)
    (clean : ∀ reception ∈ connection.receivedPushes,
      (Http3Spec.deferredPushCheck (promiseRecorded connection push raw recover).promised reception).1 = []) :
    (promiseVerdict connection message push block raw recover).pushMust = [] := by
  cases ignored : connection.role == .client && connection.discardedPushIds.contains push with
  | true =>
    simp only [promiseVerdict, Http3Spec.decodedMessageFrame, promise_wire_parse push block bounded, ignored,
      ite_true, List.flatMap_nil]
  | false =>
    simp only [promiseVerdict, Http3Spec.decodedMessageFrame, promise_wire_parse push block bounded, ignored,
      Bool.false_eq_true, ite_false]
    change ((connection.receivedPushes.filter (fun reception => reception.id == push)).map
      (fun reception => (push, Http3Spec.deferredPushCheck
        (promiseRecorded connection push raw recover).promised reception))).flatMap
      (fun entry => entry.2.1.filterMap (fun error => match error with
        | .stream code => some (entry.1, code)
        | _ => none)) = []
    simp only [List.flatMap_map, List.flatMap_eq_nil_iff]
    intro reception member
    simp [clean reception (List.mem_filter.mp member).1]

/-- Adding real pushed-response history preserves the current-stream
errors and refusal context. Deferred push errors are checked separately. -/
theorem promise_history_current (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool) (bounded : VarInt push) :
    let before := promiseVerdict { connection with receivedPushes := [] } message push block raw recover
    let after := promiseVerdict connection message push block raw recover
    after.must = before.must ∧ after.may = before.may ∧ after.mustReject = before.mustReject := by
  simp only [promiseVerdict, Http3Spec.decodedMessageFrame, promise_wire_parse push block bounded]
  split <;> exact ⟨rfl, rfl, trivial⟩

theorem promise_history_allowed (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool) (bounded : VarInt push)
    (clean : ∀ reception ∈ connection.receivedPushes,
      (Http3Spec.deferredPushCheck (promiseRecorded connection push raw recover).promised reception).1 = [])
    (outcome : Http3Spec.Outcome)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Http3Spec.Allowed
      (promiseVerdict { connection with receivedPushes := [] } message push block raw recover) outcome) :
    Http3Spec.Allowed (promiseVerdict connection message push block raw recover) outcome := by
  have current := promise_history_current connection message push block raw recover bounded
  have noPush := promise_history_push_must connection message push block raw recover bounded clean
  have beforePush := (promise_no_push_errors { connection with receivedPushes := [] }
    message push block raw recover bounded rfl).1
  have beforeMay :
      (promiseVerdict { connection with receivedPushes := [] } message push block raw recover).pushMay = [] := by
    simp [promiseVerdict, Http3Spec.decodedMessageFrame, promise_wire_parse push block bounded]
  rcases simple with rfl | ⟨code, rfl⟩ | ⟨code, rfl⟩
  all_goals simp only [Http3Spec.Allowed, current.1, current.2.1, current.2.2,
    noPush, beforePush, beforeMay, List.nil_append, List.not_mem_nil] at allowed ⊢
  all_goals tauto

theorem run_promise_history_allowed {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (message : Http3Spec.MsgState) (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool)
    (bounded : VarInt push) (outcome : Http3Spec.Outcome)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Http3Spec.Allowed (promiseVerdict (promiseSnapshot c state) message push block raw recover) outcome) :
    Http3Spec.Allowed (promiseVerdict (livePromiseSnapshot c state) message push block raw recover) outcome := by
  apply promise_history_allowed (livePromiseSnapshot c state) message push block raw recover bounded
    (run_recorded_history_clean configuration execution push raw recover) outcome simple
  exact allowed

theorem run_full_promise_history_allowed {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (message : Http3Spec.MsgState) (wire : Http3Spec.RawFrame) (push : Nat) (block : Bytes)
    (raw : List FieldLine) (recover : Bool) (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false) (outcome : Http3Spec.Outcome)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Http3Spec.Allowed (promiseVerdict (promiseSnapshot c state) message push block raw recover) outcome) :
    Http3Spec.Allowed (Http3Spec.step (livePromiseSnapshot c state) (.response message)
      (.decodedFrame wire raw recover)) outcome :=
  promise_full_allowed (livePromiseSnapshot c state) message wire push block raw recover bounded parsed
    notTunnel outcome simple
    (run_promise_history_allowed configuration execution message push block raw recover bounded outcome simple allowed)

theorem promise_recorded_history (connection : Http3Spec.ConnState) (push : Nat)
    (raw : List FieldLine) (recover : Bool) :
    (promiseRecorded connection push raw recover).receivedPushes = connection.receivedPushes := by
  unfold promiseRecorded
  split <;> rfl

/-- Processing a promise retains the full earlier progress list. Policy
cancellation is a separate local-abort step, not silent history erasure. -/
theorem full_promise_history_retained (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool)
    (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false) :
    (Http3Spec.step connection (.response message) (.decodedFrame wire raw recover)).next.1.receivedPushes =
      connection.receivedPushes := by
  rw [promise_full_next connection message wire push block raw recover bounded parsed notTunnel,
    promise_protocol_connection connection message push block raw recover bounded]
  split
  · rfl
  · exact promise_recorded_history connection push raw recover

#print axioms promise_history_push_must
#print axioms promise_history_current
#print axioms promise_history_allowed
#print axioms run_promise_history_allowed
#print axioms run_full_promise_history_allowed
#print axioms full_promise_history_retained

end Http3Engine.Refinement

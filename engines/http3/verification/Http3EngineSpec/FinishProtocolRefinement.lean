import Http3EngineSpec.ProtocolStepLifting
import Http3EngineSpec.FinishInputRefinement

namespace Http3Engine.Refinement

open Classical

noncomputable def receivingRejection (c : Config) (state : Connection) (id : Nat) (row : Stream) (interim : Bool) : Bool :=
  match receivingStream c id row (receivingMeaning row interim) with
  | .request sid _ _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway sid
  | .push push _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
      Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability
  | _ => false

theorem finish_stream_unfold (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (leftover : Bytes)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    Http3Spec.streamStep (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) (.finish leftover) =
    Http3Spec.messageFinish (promiseSnapshot c state) (receivingMessageKind c row)
      (receivingMeaning row interim) (receivingRejection c state id row interim)
      (receivingStream c id row) leftover := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role <;>
      simp [receivingStream, request, role, Http3Spec.streamStep, receivingMessageKind,
        ReceivingResponse, responseMessageKind, receivingRejection]
    all_goals congr 1; funext value; simp [receivingStream, request, role]
  · simp [receivingStream, pushed, Http3Spec.streamStep, receivingMessageKind,
      ReceivingResponse, responseMessageKind, receivingRejection]
    congr 1
    funext value
    simp [receivingStream, pushed]

theorem finish_cache_errors (c : Config) (connection : Http3Spec.ConnState) (row : Stream)
    (interim rejected : Bool) (make : Http3Spec.MsgState → Http3Spec.StreamState) :
    let legacy := finishProtocol c connection row interim rejected make
    let current := Http3Spec.messageFinish connection (receivingMessageKind c row)
      (receivingMeaning row interim) rejected make []
    legacy.must = current.must ∧ legacy.may = current.may := by
  by_cases initial : row.receiving.phase = .initial
  · cases tunnel : row.tunnel <;>
      simp [finishProtocol, finishMessageMeaning, initial, receivingMessageKind,
        Http3Spec.messageFinish, initialMessageMeaning, receivingMeaning, Http3Spec.errIf, tunnel]
  · simp [finishProtocol, finishMessageMeaning, initial, receivingMessageKind]

theorem finish_stream_summary (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    let stream := receivingStream c id row (receivingMeaning row interim)
    let verdict := Http3Spec.streamStep (promiseSnapshot c state) stream (.finish [])
    let legacy := finishProtocol c (promiseSnapshot c state) row interim
      (receivingRejection c state id row interim) (receivingStream c id row)
    verdict.must = legacy.must ∧ verdict.may = legacy.may ∧ verdict.pushMust = [] ∧
      verdict.mustReject = receivingRejection c state id row interim ∧
      verdict.next = (promiseSnapshot c state, stream) := by
  dsimp only
  rw [finish_stream_unfold c state id row interim [] message]
  have errors := finish_cache_errors c (promiseSnapshot c state) row interim
    (receivingRejection c state id row interim) (receivingStream c id row)
  exact ⟨errors.1.symm, errors.2.symm, rfl, rfl, rfl⟩

theorem finish_no_connection (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (rejected : Bool) (make : Http3Spec.MsgState → Http3Spec.StreamState) :
    (Http3Spec.messageFinish connection kind message rejected make []).must.any Http3Spec.Err.isConn = false := by
  cases kind <;> cases phase : message.phase <;> cases tunnel : message.tunnel <;>
    simp [Http3Spec.messageFinish, phase, tunnel, Http3Spec.errIf, Http3Spec.Err.isConn,
      Http3Spec.msgErr, Http3Spec.end_of_message_no_connection]

theorem checked_push_finish_deferred (c : Config) (connection : Http3Spec.ConnState)
    (row : Stream) (push : Nat) (interim rejected : Bool)
    (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (kind : row.kind = .push push) (live : row.receivingOpen = true)
    (method : Http3Spec.promisedMethod connection.promised push = (receivingMeaning row interim).method)
    (required : (finishProtocol c connection row interim rejected (.push push)).must = [])
    (optional : (finishProtocol c connection row interim rejected (.push push)).may = []) :
    (Http3Spec.deferredPushCheck connection.promised ⟨push, receivingMeaning row interim, true⟩).1 = [] := by
  cases status : row.receiving.status with
  | none => simp [Http3Spec.deferredPushCheck, method, receivingMeaning, status]
  | some value =>
    apply checked_push_deferred row interim connection.promised push true checked declaration live kind method
    intro _
    have known : row.receiving.status ≠ none := by simp [status]
    have notTunnel := checked_push_not_tunnel checked kind
    rcases checked.active live known with body | trailers
    · have protocol : finishProtocol c connection row interim rejected (.push push) =
          Http3Spec.messageFinish connection .push (receivingMeaning row interim) rejected (.push push) [] := by
        simp [finishProtocol, finishMessageMeaning, body, ReceivingResponse, kind, responseMessageKind]
      have errors := finish_body_errors row interim .push connection rejected (.push push) body notTunnel
      dsimp only at errors
      rw [← protocol, required, optional] at errors
      exact (length_complete_meaning row interim declaration notTunnel).mpr errors.symm
    · exact checked.ended live trailers known

inductive FinishProtocolRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) : Connection → Prop where
  | incomplete (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
        (.finish [])) (.streamError .requestIncomplete)) :
      FinishProtocolRefines c state id row interim
        (cancelStream c (putStream state id { row with receivingOpen := false }) id .requestIncomplete)
  | malformed (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
        (.finish [])) (.streamError .messageError)) :
      FinishProtocolRefines c state id row interim
        (cancelStream c (putStream state id { row with receivingOpen := false }) id .message)
  | complete (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
        (.finish [])) .ok) :
      FinishProtocolRefines c state id row interim (finishMessageOutput state id row)

theorem finish_protocol_refines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (live : row.receivingOpen = true) (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (interim : Bool)
    (method : ∀ push, row.kind = .push push →
      Http3Spec.promisedMethod (promiseSnapshot c state).promised push = (receivingMeaning row interim).method)
    (notRejected : receivingRejection c state id row interim = false) :
    FinishProtocolRefines c state id row interim (processFinish c state id row) := by
  have refresh : Http3Spec.refreshStream (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) =
      receivingStream c id row (receivingMeaning row interim) := by
    rcases message with request | ⟨push, pushed⟩
    · cases role : c.role <;> simp [receivingStream, request, role, Http3Spec.refreshStream]
    · simp only [receivingStream, pushed, Http3Spec.refreshStream]
      exact checked_push_refresh row interim _ push checked (method push pushed)
  have expansion : Http3Spec.step (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) (.finish []) =
      Http3Spec.checkedStreamStep (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.finish []) := by
    rw [Http3Spec.step_checked_stream _ _ (.finish []) trivial, refresh]
  obtain ⟨required, permitted, noPush, rejection, next⟩ := finish_stream_summary c state id row interim message
  have noConnection :
      (Http3Spec.streamStep (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.finish [])).must.any Http3Spec.Err.isConn = false := by
    rw [finish_stream_unfold c state id row interim [] message]
    exact finish_no_connection _ _ _ _ _
  have selected := processFinish_refines c state id row interim (promiseSnapshot c state)
    (receivingRejection c state id row interim) (receivingStream c id row) declaration message
  generalize effect : processFinish c state id row = result at selected ⊢
  cases selected with
  | closed closed => simp [live] at closed
  | incomplete error =>
    apply FinishProtocolRefines.incomplete
    rw [expansion]
    apply Http3Spec.checked_stream_stream_error
    refine ⟨Or.inl ?_, noConnection, noPush⟩
    rw [required, permitted]
    exact List.mem_append_right _ error
  | malformed error =>
    apply FinishProtocolRefines.malformed
    rw [expansion]
    apply Http3Spec.checked_stream_stream_error
    exact ⟨Or.inl (by simpa only [required, permitted, Http3Spec.msgErr] using error), noConnection, noPush⟩
  | complete clean optional =>
    apply FinishProtocolRefines.complete
    rw [expansion]
    apply Http3Spec.checked_stream_ok
    · exact ⟨required.trans clean, noPush,
        rejection.trans notRejected⟩
    · intro push meaning changed
      rw [next] at changed ⊢
      change (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised ⟨push, meaning, true⟩).1 = []
      rcases message with request | ⟨actual, pushed⟩
      · cases role : c.role <;> simp [receivingStream, request, role] at changed
      · simp only [receivingStream, pushed, Http3Spec.StreamState.push.injEq] at changed
        obtain ⟨rfl, rfl⟩ := changed
        have make : receivingStream c id row = Http3Spec.StreamState.push actual := by
          funext value
          simp [receivingStream, pushed]
        apply checked_push_finish_deferred c (promiseSnapshot c state) row _ interim
          (receivingRejection c state id row interim) checked declaration pushed live
        · exact method actual pushed
        · simpa only [make] using clean
        · simpa only [make] using optional

theorem run_finish_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (interim : Bool) :
    FinishProtocolRefines c state id row interim (processFinish c state id row) := by
  apply finish_protocol_refines c state id row (run_checked_receiving execution id row found)
    (run_received_declaration execution id row found) live message interim
  · intro push pushed
    exact (run_push_method configuration execution
      (run_receiving_push_client execution found pushed live) found pushed interim).symm
  · exact run_receiving_rejection_clear configuration execution found live message interim

theorem run_partial_finish_protocol_allowed {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (interim : Bool) (leftover : Bytes) (incomplete : leftover ≠ []) :
    Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) (.finish leftover))
      (.connError .frameError) := by
  rw [run_stream_protocol_expansion configuration execution found live message interim (.finish leftover) trivial]
  apply Http3Spec.checked_stream_connection
  apply Or.inl
  apply List.mem_append_left
  rw [finish_stream_unfold c state id row interim leftover message]
  exact partial_message_finish_error _ _ _ _ _ leftover incomplete

/-- FIN dispatch includes the complete connection-level protocol rule.
Deferred FIN remains behind its actual retained field frame; incomplete
field input selects the framing error for every nonempty residual input. -/
inductive FinishInputProtocolRefines (c : Config) (state : Connection) (id : Nat)
    (interim : Bool) : Connection → Prop where
  | idle : FinishInputProtocolRefines c state id interim state
  | control (row : Stream) (found : state.streams id = some row) (kind : row.kind = .control)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (.control row.settingsSeen) (.finish [])) (.connError .closedCriticalStream)) :
      FinishInputProtocolRefines c state id interim (connectionError state .closedCritical)
  | qpack (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .encoder ∨ row.kind = .decoder)
      (required : Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩) :
      FinishInputProtocolRefines c state id interim (connectionError state .closedCritical)
  | prefixStream (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .prefix ∨ row.kind = .pushPrefix ∨ row.kind = .ignored)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (prefixStreamMeaning row.kind) (.finish [])) .ok) :
      FinishInputProtocolRefines c state id interim (putStream state id { row with receivingOpen := false })
  | interrupted (row : Stream) (found : state.streams id = some row)
      (unfinished : incompleteFieldPending row = true)
      (allowed : ∀ leftover, leftover ≠ [] → Http3Spec.Allowed
        (Http3Spec.step (promiseSnapshot c state)
          (receivingStream c id row (receivingMeaning row interim)) (.finish leftover))
        (.connError .frameError)) :
      FinishInputProtocolRefines c state id interim
        (connectionError (putStream state id { row with receivingOpen := false, pending := [] }) .frame)
  | deferred (row : Stream) (frame : Frame) (found : state.streams id = some row)
      (held : row.pending = [.frame frame]) (field : PendingField frame) :
      FinishInputProtocolRefines c state id interim
        (putStream state id { row with pending := row.pending ++ [.finish] })
  | message (row : Stream) (found : state.streams id = some row) (empty : row.pending = [])
      (meaning : FinishProtocolRefines c state id row interim next) :
      FinishInputProtocolRefines c state id interim next

theorem run_finish_input_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (id : Nat) (interim : Bool) :
    FinishInputProtocolRefines c state id interim (receiveFinish c state id) := by
  unfold receiveFinish
  split
  · exact .idle
  · rename_i row found
    have pending := run_pending_state execution id row found
    split
    · exact .idle
    · rename_i live
      have opened : row.receivingOpen = true := by cases value : row.receivingOpen <;> simp_all
      split
      · rename_i unfinished
        apply FinishInputProtocolRefines.interrupted row found unfinished
        have occupied : row.pending ≠ [] := by
          intro empty
          simp [empty] at unfinished
        exact run_partial_finish_protocol_allowed configuration execution found opened
          (pending.2 occupied).2 interim
      · rename_i complete
        split
        · rename_i empty
          have cleared : row.pending = [] := by cases held : row.pending <;> simp_all
          cases kind : row.kind with
          | control =>
            simp only [processFinish, kind]
            apply FinishInputProtocolRefines.control row found kind
            rw [Http3Spec.step_checked_stream _ _ (.finish []) trivial]
            apply Http3Spec.checked_stream_connection
            simp [Http3Spec.refreshStream, Http3Spec.streamStep, Http3Spec.Allowed]
          | encoder =>
            simp only [processFinish, kind]
            exact .qpack row found (Or.inl kind) rfl
          | decoder =>
            simp only [processFinish, kind]
            exact .qpack row found (Or.inr kind) rfl
          | «prefix» | pushPrefix | ignored =>
            have meaning : FinishInputProtocolRefines c state id interim
                (putStream state id { row with receivingOpen := false }) :=
              .prefixStream row found (by simp [kind]) (by
                rw [Http3Spec.step_checked_stream _ _ (.finish []) trivial]
                simp [prefixStreamMeaning, kind, Http3Spec.refreshStream, Http3Spec.checkedStreamStep,
                  Http3Spec.checkPushResult, Http3Spec.streamStep, Http3Spec.Allowed])
            simpa only [processFinish, kind] using meaning
          | request =>
            apply FinishInputProtocolRefines.message row found cleared
            exact run_finish_protocol_refines configuration execution found opened (Or.inl kind) interim
          | push push =>
            apply FinishInputProtocolRefines.message row found cleared
            exact run_finish_protocol_refines configuration execution found opened (Or.inr ⟨push, kind⟩) interim
        · rename_i occupied
          split
          · exact .idle
          · rename_i notEnded
            obtain ⟨frame, held, field⟩ := pending.1.field_before_finish complete
              (Bool.eq_false_iff.mpr occupied) notEnded
            exact .deferred row frame found held field

#print axioms finish_stream_summary
#print axioms checked_push_finish_deferred
#print axioms finish_protocol_refines
#print axioms run_finish_protocol_refines
#print axioms run_partial_finish_protocol_allowed
#print axioms run_finish_input_protocol_refines

end Http3Engine.Refinement

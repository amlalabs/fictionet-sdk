import Http3EngineSpec.PushDeferredRefinement
import Http3EngineSpec.PushUsabilityRefinement

namespace Http3Spec

/-- Stream-local events pass through the connection-level late-promise
checks. Connection actions and RESET have their separate top-level rules. -/
def CheckedStreamEvent : Event → Prop
  | .reset _ | .localAbort _ | .processedRequest _ | .connClose _ | .sent _ _ => False
  | _ => True

noncomputable def refreshStream (connection : ConnState) : StreamState → StreamState
  | .push push message =>
    Http3Engine.Refinement.refreshedPush connection.promised push message
  | stream => stream

def eventEndsMessage : Event → Bool
  | .finish _ => true
  | _ => false

def checkPushResult (connection : ConnState) (event : Event) (verdict : Verdict) : Verdict :=
  match verdict.next.2 with
  | .push push message =>
    let ended := eventEndsMessage event ||
      connection.receivedPushes.any (fun old => old.id == push && old.ended)
    let reception : PushReception := ⟨push, message, ended⟩
    let (must, may) := deferredPushCheck verdict.next.1.promised reception
    { verdict with
      must := verdict.must ++ must
      may := verdict.may ++ may
      next := ({ verdict.next.1 with receivedPushes :=
        reception :: verdict.next.1.receivedPushes.filter (fun old => old.id != push) }, verdict.next.2) }
  | _ => verdict

noncomputable def checkedStreamStep (connection : ConnState) (stream : StreamState)
    (event : Event) : Verdict :=
  checkPushResult connection event
    { streamStep connection stream event with
      rejectRole := connection.role
      rejectProcessed := match stream with
        | .request sid _ _ => connection.processedRequests.contains sid
        | _ => false
      rejectAsked := match stream with
        | .response message => message.peerAskedRejected
        | _ => stream.askedRejected
      rejectSite := .resetStream stream.kind }

/-- This is an equality with the protocol's complete step, including its
late-promise checks and rejection-code context, not only streamStep. -/
theorem step_checked_stream (connection : ConnState) (stream : StreamState)
    (event : Event) (localEvent : CheckedStreamEvent event) :
    step connection stream event =
      checkedStreamStep connection (refreshStream connection stream) event := by
  cases event <;> simp only [CheckedStreamEvent] at localEvent
  all_goals cases stream <;> rfl

theorem allowed_append_ok (verdict : Verdict) (must may : List Err)
    (allowed : Allowed verdict .ok) (clean : must = []) :
    Allowed { verdict with must := verdict.must ++ must, may := verdict.may ++ may } .ok := by
  simpa only [Allowed, clean, List.append_nil] using allowed

theorem allowed_append_connection (verdict : Verdict) (must may : List Err) (error : H3Error)
    (allowed : Allowed verdict (.connError error)) :
    Allowed { verdict with must := verdict.must ++ must, may := verdict.may ++ may }
      (.connError error) := by
  simp only [Allowed, List.mem_append] at allowed ⊢
  rcases allowed with (required | permitted) | (required | permitted) | pushed | ⟨general, nonempty⟩
  · exact Or.inl (Or.inl (Or.inl required))
  · exact Or.inl (Or.inr (Or.inl permitted))
  · exact Or.inr (Or.inl (Or.inl (Or.inl required)))
  · exact Or.inr (Or.inl (Or.inr (Or.inl permitted)))
  · exact Or.inr (Or.inr (Or.inl pushed))
  · refine Or.inr (Or.inr (Or.inr ⟨general, ?_⟩))
    rcases nonempty with nonempty | pushed
    · apply Or.inl
      intro empty
      have pieces := List.append_eq_nil_iff.mp empty
      exact nonempty (by simp [(List.append_eq_nil_iff.mp pieces.1).1,
        (List.append_eq_nil_iff.mp pieces.2).1])
    · exact Or.inr pushed

theorem allowed_append_stream (verdict : Verdict) (must may : List Err) (error : H3Error)
    (allowed : Allowed verdict (.streamError error)) (noConnection : must.any Err.isConn = false) :
    Allowed { verdict with must := verdict.must ++ must, may := verdict.may ++ may }
      (.streamError error) := by
  refine ⟨?_, ?_, allowed.2.2⟩
  · rcases allowed.1 with member | ⟨general, specific, member⟩
    · apply Or.inl
      simpa only [List.mem_append] using
        (show (Err.stream error ∈ verdict.must ∨ Err.stream error ∈ must) ∨
          (Err.stream error ∈ verdict.may ∨ Err.stream error ∈ may) from
          (List.mem_append.mp member).elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inr (Or.inl h)))
    · refine Or.inr ⟨general, specific, ?_⟩
      simp only [List.mem_append] at member ⊢
      exact member.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  · simp only [List.any_append, allowed.2.1, noConnection, Bool.false_or]

theorem end_of_message_no_connection (message : MsgState) :
    (endOfMessage message).1.any Err.isConn = false := by
  cases length : message.contentLength with
  | none => simp [endOfMessage, length]
  | some amount =>
    simp only [endOfMessage, length]
    split
    · rfl
    · split <;> rfl

theorem conditional_message_no_connection (test : Bool) :
    (errIf test msgErr).any Err.isConn = false := by
  cases test <;> rfl

/-- Late promise checks can require a malformed-message stream error,
but never create a connection error that would invalidate an existing
stream-error choice. -/
theorem deferred_no_connection (promises : List (Nat × FieldList)) (reception : PushReception) :
    (deferredPushCheck promises reception).1.any Err.isConn = false := by
  unfold deferredPushCheck
  split
  · simp only [List.any_append, conditional_message_no_connection, Bool.false_or]
    split
    · exact end_of_message_no_connection _
    · rfl
  · rfl

theorem check_push_result_connection (connection : ConnState) (event : Event)
    (verdict : Verdict) (error : H3Error) (allowed : Allowed verdict (.connError error)) :
    Allowed (checkPushResult connection event verdict) (.connError error) := by
  unfold checkPushResult
  split
  · exact allowed_append_connection verdict _ _ error allowed
  · exact allowed

theorem check_push_result_stream (connection : ConnState) (event : Event)
    (verdict : Verdict) (error : H3Error) (allowed : Allowed verdict (.streamError error)) :
    Allowed (checkPushResult connection event verdict) (.streamError error) := by
  unfold checkPushResult
  split
  · exact allowed_append_stream verdict _ _ error allowed (deferred_no_connection _ _)
  · exact allowed

theorem check_push_result_ok (connection : ConnState) (event : Event)
    (verdict : Verdict) (allowed : Allowed verdict .ok)
    (clean : ∀ push message, verdict.next.2 = .push push message →
      (deferredPushCheck verdict.next.1.promised
        ⟨push, message, eventEndsMessage event ||
          connection.receivedPushes.any (fun old => old.id == push && old.ended)⟩).1 = []) :
    Allowed (checkPushResult connection event verdict) .ok := by
  unfold checkPushResult
  split
  · exact allowed_append_ok verdict _ [] allowed (clean _ _ (by assumption))
  · exact allowed

theorem checked_stream_connection (connection : ConnState) (stream : StreamState)
    (event : Event) (error : H3Error)
    (allowed : Allowed (streamStep connection stream event) (.connError error)) :
    Allowed (checkedStreamStep connection stream event) (.connError error) :=
  check_push_result_connection connection event _ error allowed

theorem checked_stream_stream_error (connection : ConnState) (stream : StreamState)
    (event : Event) (error : H3Error)
    (allowed : Allowed (streamStep connection stream event) (.streamError error)) :
    Allowed (checkedStreamStep connection stream event) (.streamError error) :=
  check_push_result_stream connection event _ error allowed

theorem checked_stream_ok (connection : ConnState) (stream : StreamState)
    (event : Event) (allowed : Allowed (streamStep connection stream event) .ok)
    (clean : ∀ push message, (streamStep connection stream event).next.2 = .push push message →
      (deferredPushCheck (streamStep connection stream event).next.1.promised
        ⟨push, message, eventEndsMessage event ||
          connection.receivedPushes.any (fun old => old.id == push && old.ended)⟩).1 = []) :
    Allowed (checkedStreamStep connection stream event) .ok :=
  check_push_result_ok connection event _ allowed clean

#print axioms step_checked_stream
#print axioms allowed_append_ok
#print axioms allowed_append_connection
#print axioms allowed_append_stream
#print axioms deferred_no_connection
#print axioms check_push_result_connection
#print axioms check_push_result_stream
#print axioms check_push_result_ok
#print axioms checked_stream_connection
#print axioms checked_stream_stream_error
#print axioms checked_stream_ok

end Http3Spec

namespace Http3Engine.Refinement

theorem run_receiving_refresh {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) (interim : Bool) :
    Http3Spec.refreshStream (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) =
      receivingStream c id row (receivingMeaning row interim) := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role <;> simp [receivingStream, request, role, Http3Spec.refreshStream]
  · simp only [receivingStream, pushed, Http3Spec.refreshStream]
    exact run_push_refresh configuration execution
      (run_receiving_push_client execution found pushed live) found pushed interim

theorem run_receiving_rejection_clear {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) (interim : Bool) :
    (match receivingStream c id row (receivingMeaning row interim) with
      | .request stream _ _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway stream
      | .push push _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
          Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability
      | _ => false) = false := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role with
    | client => simp [receivingStream, request, role]
    | server =>
      simpa only [receivingStream, request, role, promiseSnapshot, ite_true] using
        run_request_goaway configuration execution role found request live
  · simpa only [receivingStream, pushed, promiseSnapshot, run_push_goaway configuration execution found pushed live,
      Bool.false_or] using run_live_push_not_unusable configuration execution found pushed live

/-- At every reached live message row, the full protocol step uses the
engine's actual method and content-length state. No refreshed-state equality
or GOAWAY/usability assumption is required at the engine input boundary. -/
theorem run_stream_protocol_expansion {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) (interim : Bool)
    (event : Http3Spec.Event) (localEvent : Http3Spec.CheckedStreamEvent event) :
    Http3Spec.step (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) event =
    Http3Spec.checkedStreamStep (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) event := by
  rw [Http3Spec.step_checked_stream _ _ _ localEvent,
    run_receiving_refresh configuration execution found live message interim]

#print axioms run_receiving_refresh
#print axioms run_receiving_rejection_clear
#print axioms run_stream_protocol_expansion

end Http3Engine.Refinement

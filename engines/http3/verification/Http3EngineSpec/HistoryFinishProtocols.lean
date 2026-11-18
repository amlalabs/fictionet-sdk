import Http3EngineSpec.HistoryContext

namespace Http3Engine.Refinement

inductive FinishInputProtocolAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat)
    (interim : Bool) : Connection → Prop where
  | idle : FinishInputProtocolAt c state history id interim state
  | control (row : Stream) (found : state.streams id = some row) (kind : row.kind = .control)
      (allowed : Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (.control row.settingsSeen) (.finish [])) (.connError .closedCriticalStream)) :
      FinishInputProtocolAt c state history id interim (connectionError state .closedCritical)
  | qpack (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .encoder ∨ row.kind = .decoder)
      (required : Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩) :
      FinishInputProtocolAt c state history id interim (connectionError state .closedCritical)
  | prefixStream (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .prefix ∨ row.kind = .pushPrefix ∨ row.kind = .ignored)
      (allowed : Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (prefixStreamMeaning row.kind) (.finish [])) .ok) :
      FinishInputProtocolAt c state history id interim (putStream state id { row with receivingOpen := false })
  | interrupted (row : Stream) (found : state.streams id = some row)
      (unfinished : incompleteFieldPending row = true)
      (allowed : ∀ leftover, leftover ≠ [] → Http3Spec.Allowed
        (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
          (receivingStream c id row (receivingMeaning row interim)) (.finish leftover))
        (.connError .frameError)) :
      FinishInputProtocolAt c state history id interim
        (connectionError (putStream state id { row with receivingOpen := false, pending := [] }) .frame)
  | deferred (row : Stream) (frame : Frame) (found : state.streams id = some row)
      (held : row.pending = [.frame frame]) (field : PendingField frame) :
      FinishInputProtocolAt c state history id interim
        (putStream state id { row with pending := row.pending ++ [.finish] })
  | message (row : Stream) (found : state.streams id = some row) (empty : row.pending = [])
      (meaning : FinishProtocolAt c state history id row interim next) :
      FinishInputProtocolAt c state history id interim next

theorem run_finish_input_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history) (id : Nat) (interim : Bool) :
    FinishInputProtocolAt c state history id interim (receiveFinish c state id) := by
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
        apply FinishInputProtocolAt.interrupted row found unfinished
        have occupied : row.pending ≠ [] := by
          intro empty
          simp [empty] at unfinished
        intro leftover nonempty
        exact ReceivingHistory.message_allowed historyValid
          (run_message_certificates configuration execution found opened (pending.2 occupied).2)
          interim (.finish leftover) (by trivial) (by trivial) _ (Or.inr (Or.inl ⟨_, rfl⟩))
          (run_partial_finish_protocol_allowed configuration execution found opened
            (pending.2 occupied).2 interim leftover nonempty)
      · rename_i complete
        split
        · rename_i empty
          have cleared : row.pending = [] := by cases held : row.pending <;> simp_all
          cases kind : row.kind with
          | control =>
            simp only [processFinish, kind]
            apply FinishInputProtocolAt.control row found kind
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
            have meaning : FinishInputProtocolAt c state history id interim
                (putStream state id { row with receivingOpen := false }) :=
              .prefixStream row found (by simp [kind]) (by
                rw [Http3Spec.step_checked_stream _ _ (.finish []) trivial]
                simp [prefixStreamMeaning, kind, Http3Spec.refreshStream, Http3Spec.checkedStreamStep,
                  Http3Spec.checkPushResult, Http3Spec.streamStep, Http3Spec.Allowed])
            simpa only [processFinish, kind] using meaning
          | request =>
            apply FinishInputProtocolAt.message row found cleared
            apply finish_protocol_restore_history historyValid
              (run_message_certificates configuration execution found opened (Or.inl kind))
            exact run_finish_protocol_refines configuration execution found opened (Or.inl kind) interim
          | push push =>
            apply FinishInputProtocolAt.message row found cleared
            apply finish_protocol_restore_history historyValid
              (run_message_certificates configuration execution found opened (Or.inr ⟨push, kind⟩))
            exact run_finish_protocol_refines configuration execution found opened (Or.inr ⟨push, kind⟩) interim
        · rename_i occupied
          split
          · exact .idle
          · rename_i notEnded
            obtain ⟨frame, held, field⟩ := pending.1.field_before_finish complete
              (Bool.eq_false_iff.mpr occupied) notEnded
            exact .deferred row frame found held field

#print axioms run_finish_input_with_history

end Http3Engine.Refinement

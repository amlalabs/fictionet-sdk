import Http3EngineSpec.ResumeRefinement

namespace Http3Engine.Refinement

theorem partial_message_finish_error (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (rejected : Bool) (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (leftover : Bytes) (incomplete : leftover ≠ []) :
    Http3Spec.Err.conn .frameError ∈ (Http3Spec.messageFinish connection kind message rejected make leftover).must := by
  cases leftover with
  | nil => exact False.elim (incomplete rfl)
  | cons first rest => simp [Http3Spec.messageFinish, Http3Spec.errIf]

def incompleteFieldPending (row : Stream) : Bool :=
  row.pending.any (fun item => match item with | .started _ | .required _ => true | _ => false)

def prefixStreamMeaning : Kind → Http3Spec.StreamState
  | .prefix => .awaitingType
  | .pushPrefix => .awaitingPushId
  | _ => .discarded

theorem PendingOrder.field_before_finish {items : List Pending} (order : PendingOrder items)
    (complete : ¬ items.any (fun item => match item with | .started _ | .required _ => true | _ => false) = true)
    (occupied : items.isEmpty = false) (notEnded : Pending.finish ∉ items) :
    ∃ frame, items = [.frame frame] ∧ PendingField frame := by
  cases order with
  | empty => simp at occupied
  | required count wire => simp at complete
  | started head wire => simp at complete
  | frame frame field => exact ⟨frame, rfl, field⟩
  | frameFinish frame field => simp at notEnded
  | finish => simp at notEnded

inductive FinishReceptionRefines (c : Config) (state : Connection) (id : Nat)
    (interim : Bool) : Connection → Prop where
  | idle : FinishReceptionRefines c state id interim state
  | control (row : Stream) (found : state.streams id = some row) (kind : row.kind = .control)
      (required : Http3Spec.Err.conn .closedCriticalStream ∈
        (Http3Spec.streamStep (settingsMeaning c state) (.control row.settingsSeen) (.finish [])).must) :
      FinishReceptionRefines c state id interim (connectionError state .closedCritical)
  | qpack (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .encoder ∨ row.kind = .decoder)
      (required : Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩) :
      FinishReceptionRefines c state id interim (connectionError state .closedCritical)
  | prefixStream (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .prefix ∨ row.kind = .pushPrefix ∨ row.kind = .ignored)
      (allowed : Http3Spec.Allowed
        (Http3Spec.streamStep (promiseSnapshot c state) (prefixStreamMeaning row.kind) (.finish [])) .ok) :
      FinishReceptionRefines c state id interim (putStream state id { row with receivingOpen := false })
  | interrupted (row : Stream) (found : state.streams id = some row)
      (unfinished : incompleteFieldPending row = true)
      (required : ∀ leftover, leftover ≠ [] → Http3Spec.Err.conn .frameError ∈
        (Http3Spec.messageFinish (promiseSnapshot c state) (receivingMessageKind c row)
          (receivingMeaning row interim) false (receivingStream c id row) leftover).must) :
      FinishReceptionRefines c state id interim
        (connectionError (putStream state id { row with receivingOpen := false, pending := [] }) .frame)
  | deferred (row : Stream) (frame : Frame) (found : state.streams id = some row)
      (held : row.pending = [.frame frame]) (field : PendingField frame) :
      FinishReceptionRefines c state id interim
        (putStream state id { row with pending := row.pending ++ [.finish] })
  | message (row : Stream) (found : state.streams id = some row) (empty : row.pending = [])
      (meaning : MessageFinishRefines c state id row interim (promiseSnapshot c state)
        false (receivingStream c id row) next) :
      FinishReceptionRefines c state id interim next

/-- FIN is processed only after earlier field input. An incomplete prefix
selects the protocol framing error; a held complete field frame defers FIN
without changing HTTP or QPACK meaning. Actual message completion is checked
against the declaration derived from this execution. -/
theorem run_finish_reception_refines {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    (id : Nat) (interim : Bool) :
    FinishReceptionRefines c state id interim (receiveFinish c state id) := by
  classical
  unfold receiveFinish
  split
  · exact .idle
  · rename_i row found
    have pending := run_pending_state execution id row found
    split
    · exact .idle
    · split
      · rename_i unfinished
        apply FinishReceptionRefines.interrupted row found unfinished
        exact partial_message_finish_error _ _ _ _ _
      · rename_i complete
        split
        · rename_i empty
          have cleared : row.pending = [] := by cases held : row.pending <;> simp_all
          cases kind : row.kind with
          | control =>
            simp only [processFinish, kind]
            exact .control row found kind (by simp [Http3Spec.streamStep])
          | encoder =>
            simp only [processFinish, kind]
            exact .qpack row found (Or.inl kind) rfl
          | decoder =>
            simp only [processFinish, kind]
            exact .qpack row found (Or.inr kind) rfl
          | «prefix» | pushPrefix | ignored =>
            have meaning : FinishReceptionRefines c state id interim
                (putStream state id { row with receivingOpen := false }) :=
              .prefixStream row found (by simp [kind])
                (by simp [prefixStreamMeaning, kind, Http3Spec.streamStep, Http3Spec.Allowed])
            simpa only [processFinish, kind] using meaning
          | request =>
            apply FinishReceptionRefines.message row found cleared
            exact run_processFinish_refines execution found interim _ false (receivingStream c id row) (Or.inl kind)
          | push push =>
            apply FinishReceptionRefines.message row found cleared
            exact run_processFinish_refines execution found interim _ false (receivingStream c id row) (Or.inr ⟨push, kind⟩)
        · rename_i occupied
          split
          · exact .idle
          · rename_i notEnded
            obtain ⟨frame, held, field⟩ := pending.1.field_before_finish complete
              (Bool.eq_false_iff.mpr occupied) notEnded
            exact .deferred row frame found held field

#print axioms partial_message_finish_error
#print axioms run_finish_reception_refines

end Http3Engine.Refinement

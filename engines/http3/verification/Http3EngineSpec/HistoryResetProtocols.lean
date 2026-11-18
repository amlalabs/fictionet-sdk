import Http3EngineSpec.AbortDispatchRefinement

namespace Http3Engine.Refinement

open Classical

theorem message_reset_with_history_allowed (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (row : Stream)
    (code : Nat) (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
      (receivingStream c id row (receivingMeaning row false)) (.reset code)) .ok := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role <;> simp [receivingStream, request, role, Http3Spec.step,
      Http3Spec.streamStep, Http3Spec.Allowed]
  · simp [receivingStream, pushed, Http3Spec.step, Http3Spec.Allowed]

inductive ResetReceptionAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (error : Error) : Connection → Prop where
  | idle : ResetReceptionAt c state history id error state
  | control (row : Stream) (found : state.streams id = some row) (kind : row.kind = .control)
      (required : Http3Spec.Err.conn .closedCriticalStream ∈
        (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (.control row.settingsSeen) (.reset error.code)).must) :
      ResetReceptionAt c state history id error (connectionError state .closedCritical)
  | qpack (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .encoder ∨ row.kind = .decoder)
      (required : Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩) :
      ResetReceptionAt c state history id error (connectionError state .closedCritical)
  | prefixStream (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .prefix ∨ row.kind = .pushPrefix ∨ row.kind = .ignored)
      (allowed : Http3Spec.Allowed (Http3Spec.streamStep { promiseSnapshot c state with receivedPushes := history }
        (match row.kind with | .prefix => .awaitingType | .pushPrefix => .awaitingPushId | _ => .discarded)
        (.reset error.code)) .ok) :
      ResetReceptionAt c state history id error (putStream state id { row with receivingOpen := false })
  | message (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .request ∨ ∃ push, row.kind = .push push)
      (allowed : Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row false)) (.reset error.code)) .ok)
      (meaning : PeerAbortMeaning c row error.code code) :
      ResetReceptionAt c state history id error (resetMessageEffect c state id row code)

/-- RESET carries the actual numeric peer error. It closes critical streams
with the mandated connection error; ordinary resets are accepted by the
protocol, with independently writable responses and completed responses
preserved by the concrete effect. -/
theorem receive_reset_with_history (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (error : Error) :
    ResetReceptionAt c state history id error (receiveReset c state id error) := by
  unfold receiveReset
  split
  · exact .idle
  · rename_i row found
    cases kind : row.kind with
    | control =>
      exact .control row found kind (by simp [Http3Spec.step, Http3Spec.streamStep])
    | encoder => exact .qpack row found (Or.inl kind) rfl
    | decoder => exact .qpack row found (Or.inr kind) rfl
    | «prefix» | pushPrefix | ignored =>
      have meaning : ResetReceptionAt c state history id error
          (putStream state id { row with receivingOpen := false }) :=
        .prefixStream row found (by simp [kind])
          (by simp [kind, Http3Spec.streamStep, Http3Spec.Allowed])
      simpa only [kind] using meaning
    | request | push push =>
      simp only
      split
      · exact .idle
      · have message : row.kind = .request ∨ ∃ push, row.kind = .push push := by simp [kind]
        have meaning := ResetReceptionAt.message row found message
          (message_reset_with_history_allowed c state history id row error.code message) (peerCode_meaning c row error)
        simpa only [resetMessageEffect, resetReceiveHalf, kind] using meaning

#print axioms message_reset_with_history_allowed
#print axioms receive_reset_with_history

end Http3Engine.Refinement

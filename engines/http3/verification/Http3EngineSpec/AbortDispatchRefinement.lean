import Http3EngineSpec.PeerAbortRefinement
import Http3EngineSpec.RetainedFrameRefinement

namespace Http3Engine.Refinement

open Classical

def resetReceiveHalf (c : Config) (state : Connection) (id : Nat) (row : Stream) : Connection :=
  abandon c (putStream state id { row with
    receivingOpen := false
    pending := []
    receiving := if row.receiving.complete then row.receiving else { row.receiving with phase := .abandoned } }) id

noncomputable def resetMessageEffect (c : Config) (state : Connection) (id : Nat) (row : Stream) (code : Error) : Connection :=
  let next := resetReceiveHalf c state id row
  if row.tunnel then cancelStream c next id .connect
  else if c.role = .server then emit next [] [.requestAborted id]
  else if row.receiving.complete then next
  else
    let cancelled := cancelStream c next id code (code == .requestRejected)
    if code = .versionFallback then emit cancelled [] [.fallback] else cancelled

theorem message_reset_allowed (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (code : Nat) (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row false)) (.reset code)) .ok := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role <;> simp [receivingStream, request, role, Http3Spec.step,
      Http3Spec.streamStep, Http3Spec.Allowed]
  · simp [receivingStream, pushed, Http3Spec.step, Http3Spec.Allowed]

inductive ResetReceptionRefines (c : Config) (state : Connection) (id : Nat) (error : Error) : Connection → Prop where
  | idle : ResetReceptionRefines c state id error state
  | control (row : Stream) (found : state.streams id = some row) (kind : row.kind = .control)
      (required : Http3Spec.Err.conn .closedCriticalStream ∈
        (Http3Spec.step (promiseSnapshot c state) (.control row.settingsSeen) (.reset error.code)).must) :
      ResetReceptionRefines c state id error (connectionError state .closedCritical)
  | qpack (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .encoder ∨ row.kind = .decoder)
      (required : Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩) :
      ResetReceptionRefines c state id error (connectionError state .closedCritical)
  | prefixStream (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .prefix ∨ row.kind = .pushPrefix ∨ row.kind = .ignored)
      (allowed : Http3Spec.Allowed (Http3Spec.streamStep (promiseSnapshot c state)
        (match row.kind with | .prefix => .awaitingType | .pushPrefix => .awaitingPushId | _ => .discarded)
        (.reset error.code)) .ok) :
      ResetReceptionRefines c state id error (putStream state id { row with receivingOpen := false })
  | message (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .request ∨ ∃ push, row.kind = .push push)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row false)) (.reset error.code)) .ok)
      (meaning : PeerAbortMeaning c row error.code code) :
      ResetReceptionRefines c state id error (resetMessageEffect c state id row code)

/-- RESET carries the actual numeric peer error. It closes critical streams
with the mandated connection error; ordinary resets are accepted by the
protocol, with independently writable responses and completed responses
preserved by the concrete effect. -/
theorem receive_reset_refines (c : Config) (state : Connection) (id : Nat) (error : Error) :
    ResetReceptionRefines c state id error (receiveReset c state id error) := by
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
      have meaning : ResetReceptionRefines c state id error
          (putStream state id { row with receivingOpen := false }) :=
        .prefixStream row found (by simp [kind])
          (by simp [kind, Http3Spec.streamStep, Http3Spec.Allowed])
      simpa only [kind] using meaning
    | request | push push =>
      simp only
      split
      · exact .idle
      · have message : row.kind = .request ∨ ∃ push, row.kind = .push push := by simp [kind]
        have meaning := ResetReceptionRefines.message row found message
          (message_reset_allowed c state id row error.code message) (peerCode_meaning c row error)
        simpa only [resetMessageEffect, resetReceiveHalf, kind] using meaning

#print axioms message_reset_allowed
#print axioms receive_reset_refines

end Http3Engine.Refinement

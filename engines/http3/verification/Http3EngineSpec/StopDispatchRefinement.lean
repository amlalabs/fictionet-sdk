import Http3EngineSpec.AbortDispatchRefinement

namespace Http3Engine.Refinement

open Classical

/-- The HTTP error registry treats request and push aborts identically in
the two QUIC directions. Unknown unidirectional streams are deliberately
excluded: their recommended STOP_SENDING code has a different context. -/
theorem message_abort_code_meanings (role : Role) (kind : Http3Spec.AbortStream)
    (asked : Bool) (code : Nat) (connectRequest : Option Bool)
    (message : kind = .request ∨ kind = .push) :
    Http3Spec.codeMeanings role (.resetStream kind) asked code connectRequest =
      Http3Spec.codeMeanings role (.stopSending kind) asked code connectRequest := by
  rcases message with rfl | rfl <;>
    unfold Http3Spec.codeMeanings <;>
    cases known : Http3Spec.knownErrorCode code with
    | none => rfl
    | some error =>
      cases error <;> simp [Http3Spec.unexpectedCode, Http3Spec.expectedCode,
        Http3Spec.CodeSite.onRequest, Http3Spec.CodeSite.onMessage]

theorem client_request_stop_context (asked : Bool) (code : Nat) (connectRequest : Option Bool) :
    Http3Spec.codeMeanings .client (.stopSending .request) asked code connectRequest =
      Http3Spec.codeMeanings .client (.stopSending .request) false code connectRequest := by
  unfold Http3Spec.codeMeanings
  cases known : Http3Spec.knownErrorCode code with
  | none => rfl
  | some error =>
    cases error <;> simp [Http3Spec.unexpectedCode, Http3Spec.expectedCode,
      Http3Spec.CodeSite.onRequest, Http3Spec.CodeSite.onMessage]

theorem push_stop_context (role : Role) (asked : Bool) (code : Nat) (connectRequest : Option Bool) :
    Http3Spec.codeMeanings role (.stopSending .push) asked code connectRequest =
      Http3Spec.codeMeanings role (.stopSending .push) false code (some false) := by
  unfold Http3Spec.codeMeanings
  cases known : Http3Spec.knownErrorCode code with
  | none => rfl
  | some error =>
    cases error <;> simp [Http3Spec.unexpectedCode, Http3Spec.expectedCode,
      Http3Spec.CodeSite.onRequest, Http3Spec.CodeSite.onMessage]

/-- Server pushes are locally opened sending streams; request streams
retain their actual request method and rejected-request context. -/
def stoppingStream (c : Config) (id : Nat) (row : Stream) : Http3Spec.StreamState :=
  match row.kind with
  | .push _ => if c.role = .server then .own .push
      else receivingStream c id row (receivingMeaning row false)
  | _ => receivingStream c id row (receivingMeaning row false)

theorem message_stop_codes (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (code : Nat) (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    (Http3Spec.streamStep (promiseSnapshot c state) (stoppingStream c id row)
      (.stopSending code)).peerCodes =
    Http3Spec.codeMeanings c.role
      (.stopSending (if row.kind = .request then .request else .push))
      row.peerAskedRejected code
      (some ((values row.requestFields ":method").head? == some (ascii "CONNECT"))) := by
  have connect : ascii "CONNECT" = Http3Spec.lit "CONNECT" := by decide +kernel
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role <;>
      simp [stoppingStream, receivingStream, request, role, Http3Spec.streamStep,
        promiseSnapshot, Http3Spec.StreamState.kind, Http3Spec.StreamState.askedRejected,
        Http3Spec.StreamState.connectRequest, receivingMeaning, connect,
        client_request_stop_context]
  · cases role : c.role <;>
      simp [stoppingStream, receivingStream, pushed, role, Http3Spec.streamStep,
        promiseSnapshot, Http3Spec.StreamState.kind, Http3Spec.StreamState.askedRejected,
        Http3Spec.StreamState.connectRequest, push_stop_context]

theorem message_stop_allowed (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (code : Nat) (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    Http3Spec.Allowed (Http3Spec.streamStep (promiseSnapshot c state)
      (stoppingStream c id row) (.stopSending code)) .ok := by
  rcases message with request | ⟨push, pushed⟩ <;> cases role : c.role <;>
    simp [stoppingStream, receivingStream, *, Http3Spec.streamStep, Http3Spec.Allowed]

inductive PeerStopMeaning (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (code : Nat) : Error → Prop where
  | http (meaning : Http3Spec.H3Error)
      (shared : meaning ∈ (Http3Spec.streamStep (promiseSnapshot c state)
        (stoppingStream c id row) (.stopSending code)).peerCodes) :
      PeerStopMeaning c state id row code (Error.ofHttpError meaning)
  | qpack (codeIs : code = 0x200) : PeerStopMeaning c state id row code .decompression

theorem peer_stop_meaning (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    PeerStopMeaning c state id row error.code (peerCode c row error) := by
  have abortMeaning := peerCode_meaning c row error
  generalize interpreted : peerCode c row error = result at abortMeaning ⊢
  cases abortMeaning with
  | qpack codeIs => exact .qpack codeIs
  | http meaning shared =>
    apply PeerStopMeaning.http meaning
    rw [message_stop_codes c state id row error.code message]
    rw [message_abort_code_meanings c.role _ row.peerAskedRejected error.code _
      (by split <;> simp)] at shared
    exact shared

def stopSendHalf (state : Connection) (id : Nat) (row : Stream) (code : Error) : Connection :=
  emit (putStream state id { row with
    sendingOpen := false
    peerAskedRejected := row.peerAskedRejected || code == .requestRejected })
    (if row.sendingOpen then [.reset id code] else []) []

noncomputable def stopMessageEffect (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (code : Error) : Connection :=
  let next := stopSendHalf state id row code
  if row.tunnel then cancelStream c next id .connect
  else if c.role = .client ∧ (code = .requestRejected ∨ code = .requestCancelled) then
    cancelStream c next id .requestCancelled (code == .requestRejected)
  else match row.kind with
    | .push push => if c.role = .server ∧ row.sendingOpen = true then rejectPush c next push else next
    | _ => next

theorem stop_sending_half (state : Connection) (id : Nat) (row : Stream) (code : Error) :
    (stopSendHalf state id row code).streams id = some { row with
      sendingOpen := false
      peerAskedRejected := row.peerAskedRejected || code == .requestRejected } ∧
    (stopSendHalf state id row code).lower =
      state.lower ++ (if row.sendingOpen then [.reset id code] else []) := by
  simp [stopSendHalf, emit, putStream]

inductive StopReceptionRefines (c : Config) (state : Connection) (id : Nat)
    (error : Error) : Connection → Prop where
  | absent (found : state.streams id = none) : StopReceptionRefines c state id error state
  | control (row : Stream) (found : state.streams id = some row) (kind : row.kind = .control)
      (required : Http3Spec.Err.conn .closedCriticalStream ∈
        (Http3Spec.streamStep (promiseSnapshot c state) (.own .control) (.stopSending error.code)).must) :
      StopReceptionRefines c state id error (connectionError state .closedCritical)
  | qpack (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .encoder ∨ row.kind = .decoder)
      (required : Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩) :
      StopReceptionRefines c state id error (connectionError state .closedCritical)
  | ignored (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .prefix ∨ row.kind = .pushPrefix ∨ row.kind = .ignored)
      (allowed : Http3Spec.Allowed (Http3Spec.streamStep (promiseSnapshot c state)
        (match row.kind with | .prefix => .awaitingType | .pushPrefix => .awaitingPushId | _ => .discarded)
        (.stopSending error.code)) .ok) :
      StopReceptionRefines c state id error state
  | message (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .request ∨ ∃ push, row.kind = .push push)
      (allowed : Http3Spec.Allowed (Http3Spec.streamStep (promiseSnapshot c state)
        (stoppingStream c id row) (.stopSending error.code)) .ok)
      (meaning : PeerStopMeaning c state id row error.code code) :
      StopReceptionRefines c state id error (stopMessageEffect c state id row code)

/-- Every STOP_SENDING branch retains its actual numeric error meaning and
concrete effect: reset only an open sending half, then apply tunnel failure,
client rejection/cancellation, or local push cancellation as appropriate. -/
theorem receive_stop_refines (c : Config) (state : Connection) (id : Nat) (error : Error) :
    StopReceptionRefines c state id error (receiveStop c state id error) := by
  unfold receiveStop
  split
  · exact .absent ‹_›
  · rename_i row found
    cases kind : row.kind with
    | control => exact .control row found kind (by simp [Http3Spec.streamStep])
    | encoder => exact .qpack row found (Or.inl kind) rfl
    | decoder => exact .qpack row found (Or.inr kind) rfl
    | «prefix» | pushPrefix | ignored =>
      exact .ignored row found (by simp [kind])
        (by simp [kind, Http3Spec.streamStep, Http3Spec.Allowed])
    | request | push push =>
      have message : row.kind = .request ∨ ∃ push, row.kind = .push push := by simp [kind]
      have meaning := StopReceptionRefines.message row found message
        (message_stop_allowed c state id row error.code message)
        (peer_stop_meaning c state id row error message)
      simpa only [stopMessageEffect, stopSendHalf, kind] using meaning

#print axioms message_abort_code_meanings
#print axioms message_stop_codes
#print axioms peer_stop_meaning
#print axioms stop_sending_half
#print axioms receive_stop_refines

end Http3Engine.Refinement

import Http3EngineSpec.PeerErrorRefinement

namespace Http3Engine.Refinement

theorem reset_control (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (control : row.kind = .control) :
    receiveReset c state id error = connectionError state .closedCritical ∧
    Http3Spec.Err.conn .closedCriticalStream ∈
      (Http3Spec.streamStep connection (.control row.settingsSeen) (.reset error.code)).must := by
  simp [receiveReset, found, control, Http3Spec.streamStep]

theorem stop_control (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (control : row.kind = .control) :
    receiveStop c state id error = connectionError state .closedCritical ∧
    Http3Spec.Err.conn .closedCriticalStream ∈
      (Http3Spec.streamStep connection (.own .control) (.stopSending error.code)).must := by
  simp [receiveStop, found, control, Http3Spec.streamStep]

theorem abort_qpack (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (found : state.streams id = some row)
    (critical : row.kind = .encoder ∨ row.kind = .decoder) :
    receiveReset c state id error = connectionError state .closedCritical ∧
    receiveStop c state id error = connectionError state .closedCritical ∧
    Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩ := by
  rcases critical with encoder | decoder <;>
    simp [receiveReset, receiveStop, *, Qpack.onCriticalStreamClosed]

theorem reset_prefix (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix) :
    receiveReset c state id error = putStream state id { row with receivingOpen := false } ∧
    (Http3Spec.streamStep connection .awaitingType (.reset error.code)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingType (.reset error.code)).next =
      (connection, .discarded) := by
  simp [receiveReset, found, kindPrefix, Http3Spec.streamStep]

theorem reset_push_prefix (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .pushPrefix) :
    receiveReset c state id error = putStream state id { row with receivingOpen := false } ∧
    (Http3Spec.streamStep connection .awaitingPushId (.reset error.code)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingPushId (.reset error.code)).next =
      (connection, .discarded) := by
  simp [receiveReset, found, kindPrefix, Http3Spec.streamStep]

theorem abandon_sending_open (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (found : state.streams id = some row) :
    ∃ next, (abandon c state id).streams id = some next ∧ next.sendingOpen = row.sendingOpen ∧
      next.receiving = row.receiving := by
  simp only [abandon, found]
  split
  · exact ⟨row, found, rfl, rfl⟩
  · exact ⟨{ row with decodingAbandoned := true }, by simp [putStream], rfl, rfl⟩

theorem reset_server_request (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (found : state.streams id = some row)
    (request : row.kind = .request) (server : c.role = .server)
    (openReceive : row.receivingOpen = true) (http : row.tunnel = false) :
    receiveReset c state id error =
      emit (abandon c (putStream state id { row with
        receivingOpen := false, pending := []
        receiving := if row.receiving.complete then row.receiving
          else { row.receiving with phase := .abandoned } }) id) [] [.requestAborted id] ∧
    PeerAbortMeaning c row error.code (peerCode c row error) := by
  exact ⟨by simp [receiveReset, found, request, server, openReceive, http],
    peerCode_meaning c row error⟩

theorem reset_completed_response (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (error : Error) (found : state.streams id = some row)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (client : c.role = .client) (openReceive : row.receivingOpen = true)
    (http : row.tunnel = false) (complete : row.receiving.complete = true) :
    receiveReset c state id error =
      abandon c (putStream state id { row with receivingOpen := false, pending := [] }) id ∧
    ∃ next, (receiveReset c state id error).streams id = some next ∧
      next.sendingOpen = row.sendingOpen ∧ next.receiving = row.receiving := by
  have output : receiveReset c state id error =
      abandon c (putStream state id { row with receivingOpen := false, pending := [] }) id := by
    rcases message with request | ⟨push, pushed⟩ <;>
      simp [receiveReset, *]
  refine ⟨output, ?_⟩
  rw [output]
  exact abandon_sending_open c _ id
    { row with receivingOpen := false, pending := [] } (by simp [putStream])

#print axioms reset_control
#print axioms stop_control
#print axioms abort_qpack
#print axioms reset_prefix
#print axioms reset_push_prefix
#print axioms abandon_sending_open
#print axioms reset_server_request
#print axioms reset_completed_response

end Http3Engine.Refinement

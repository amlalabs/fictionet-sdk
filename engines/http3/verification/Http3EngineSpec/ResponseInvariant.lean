import Http3EngineSpec.ResponseFacts

namespace Http3Engine.Refinement

theorem ResponseState.putStream {state : Connection} (valid : ResponseState state)
    (id : Nat) (row : Stream) (declaration : CheckedReceiving row) :
    ResponseState (Http3Engine.putStream state id row) := by
  intro other foundRow found
  simp only [Http3Engine.putStream] at found
  split at found
  · cases found; exact declaration
  · exact valid other foundRow found

theorem ResponseState.emit {state : Connection} (valid : ResponseState state)
    (lower : List Lower := []) (upper : List Upper := []) :
    ResponseState (Http3Engine.emit state lower upper) := valid

theorem ResponseState.connectionError {state : Connection} (valid : ResponseState state)
    (error : Error) : ResponseState (Http3Engine.connectionError state error) := valid

theorem ResponseState.emitControl {state : Connection} (valid : ResponseState state)
    (frame : Frame) : ResponseState (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem ResponseState.abandon {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) : ResponseState (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.putStream id _ (valid id row found)

theorem ResponseState.cancelStream {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (error : Error) (known : Bool := false) :
    ResponseState (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    dsimp only
    apply ResponseState.emit
    have changed := (valid.putStream id
      { row with
        receivingOpen := false
        sendingOpen := false
        pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      (valid id row found).shut).abandon c id
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem ResponseState.faultResult {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (fault : Fault) (escalate : Bool) :
    ResponseState (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid.connectionError _
  · exact valid.cancelStream c id _

theorem ResponseState.oversizedHeaders {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (row : Stream) (declaration : CheckedReceiving row) :
    ResponseState (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · dsimp only
    apply ResponseState.emit
    apply ResponseState.abandon
    apply valid.putStream
    exact declaration.shut
  · exact valid.cancelStream c id .message

theorem ResponseState.messageData {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (row : Stream) (bytes : Bytes)
    (declaration : CheckedReceiving row) :
    ResponseState (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid.connectionError .frameUnexpected
    · dsimp only
      split
      · exact valid.cancelStream c id .message
      · apply valid.putStream
        exact declaration.data (by simpa using (show ¬ row.receiving.phase ≠ .body from by assumption)) _

theorem ResponseState.messageHeaders {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool)
    (declaration : CheckedReceiving row)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    ResponseState (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders c id row declaration
  · split
    · exact valid.connectionError .frameUnexpected
    · split
      · split
        · split
          · exact valid.cancelStream c id .message
          · split
            · exact valid.cancelStream c id .message
            · split
              · exact valid
              · apply valid.putStream
                apply CheckedReceiving.headers row fields _ _ message
                · exact Classical.not_not.mp (by assumption)
                · intro connected
                  exact (of_decide_eq_true connected).1
        · split
          · apply valid.putStream
            exact CheckedReceiving.no_response _ rfl declaration.tunnelKind
          · exact valid.cancelStream c id .message
      · split
        · rename_i accepted
          apply valid.putStream
          exact declaration.trailers accepted.2
        · exact valid.cancelStream c id .message
      · exact valid.connectionError .frameUnexpected

#print axioms initial_response_state
#print axioms ResponseState.messageData
#print axioms ResponseState.messageHeaders

end Http3Engine.Refinement

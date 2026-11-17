import Http3EngineSpec.ReceivingTransition

namespace Http3Engine.Refinement

/-- Each retained receive cache was initialized empty or came from an
accepted header declaration, interpreted by the shared HTTP grammar. -/
def ReceivingState (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → ReceivedDeclaration row

theorem empty_received_declaration (row : Stream) (empty : row.receiving = {}) :
    ReceivedDeclaration row := by
  simp [ReceivedDeclaration, empty, contentLength, HttpSemantics.contentLength,
    Http3Spec.Fields.projectFields, HttpSemantics.evaluatedValues]

theorem initial_receiving_state (c : Config) (n : Negotiated) : ReceivingState (initial c n) := by
  simp [ReceivingState, initial]

theorem ReceivingState.putStream {state : Connection} (valid : ReceivingState state)
    (id : Nat) (row : Stream) (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.putStream state id row) := by
  intro other foundRow found
  simp only [Http3Engine.putStream] at found
  split at found
  · cases found; exact declaration
  · exact valid other foundRow found

theorem ReceivingState.emit {state : Connection} (valid : ReceivingState state)
    (lower : List Lower := []) (upper : List Upper := []) :
    ReceivingState (Http3Engine.emit state lower upper) := valid

theorem ReceivingState.connectionError {state : Connection} (valid : ReceivingState state)
    (error : Error) : ReceivingState (Http3Engine.connectionError state error) := valid

theorem ReceivingState.emitControl {state : Connection} (valid : ReceivingState state)
    (frame : Frame) : ReceivingState (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem ReceivingState.abandon {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) : ReceivingState (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.putStream id _ (valid id row found)

theorem ReceivingState.cancelStream {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (error : Error) (known : Bool := false) :
    ReceivingState (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    dsimp only
    apply ReceivingState.emit
    have changed := (valid.putStream id
      { row with
        receivingOpen := false
        sendingOpen := false
        pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      (valid id row found)).abandon c id
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem ReceivingState.faultResult {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (fault : Fault) (escalate : Bool) :
    ReceivingState (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid.connectionError _
  · exact valid.cancelStream c id _

theorem ReceivingState.oversizedHeaders {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (row : Stream) (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · dsimp only
    apply ReceivingState.emit
    apply ReceivingState.abandon
    apply valid.putStream
    exact declaration
  · exact valid.cancelStream c id .message

theorem ReceivingState.messageData {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (row : Stream) (bytes : Bytes)
    (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid.connectionError .frameUnexpected
    · dsimp only
      split
      · exact valid.cancelStream c id .message
      · apply valid.putStream
        exact declaration

theorem ReceivingState.messageHeaders {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool)
    (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.messageHeaders c state id row raw repair) := by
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
                rfl
        · split
          · apply valid.putStream
            rfl
          · exact valid.cancelStream c id .message
      · split
        · apply valid.putStream
          exact declaration
        · exact valid.cancelStream c id .message
      · exact valid.connectionError .frameUnexpected

#print axioms initial_receiving_state
#print axioms ReceivingState.messageData
#print axioms ReceivingState.messageHeaders

end Http3Engine.Refinement

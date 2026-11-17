import Http3EngineSpec

namespace Http3Engine.Refinement

/-- A live receive direction of either QPACK stream is routed to the
same connection-owned critical-stream identity. -/
def CriticalRow (state : Connection) (id : Nat) (row : Stream) : Prop :=
  row.receivingOpen = true →
    (row.kind = .encoder → state.peerEncoder = some id) ∧
    (row.kind = .decoder → state.peerDecoder = some id) ∧
    (row.kind = .control → state.peerControl = some id)

def CriticalRouting (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → CriticalRow state id row

theorem initial_critical_routing (c : Config) (n : Negotiated) : CriticalRouting (initial c n) := by
  simp [CriticalRouting, initial]

theorem CriticalRow.closed (state : Connection) (id : Nat) (row : Stream)
    (closed : row.receivingOpen = false) : CriticalRow state id row := by
  simp [CriticalRow, closed]

theorem CriticalRow.other (state : Connection) (id : Nat) (row : Stream)
    (encoder : row.kind ≠ .encoder) (decoder : row.kind ≠ .decoder)
    (control : row.kind ≠ .control) : CriticalRow state id row := by
  simp [CriticalRow, encoder, decoder, control]

theorem CriticalRouting.putStream {state : Connection} (valid : CriticalRouting state)
    (id : Nat) (row : Stream) (routing : CriticalRow state id row) :
    CriticalRouting (Http3Engine.putStream state id row) := by
  intro other present found
  simp only [Http3Engine.putStream] at found
  split at found
  · rename_i same
    subst other
    cases found
    exact routing
  · exact valid other present found

theorem CriticalRouting.emit {state : Connection} (valid : CriticalRouting state)
    (lower : List Lower := []) (upper : List Upper := []) :
    CriticalRouting (Http3Engine.emit state lower upper) := valid

theorem CriticalRouting.connectionError {state : Connection} (valid : CriticalRouting state)
    (error : Error) : CriticalRouting (Http3Engine.connectionError state error) := valid

theorem CriticalRouting.putPush {state : Connection} (valid : CriticalRouting state)
    (id : Nat) (push : Push) : CriticalRouting (Http3Engine.putPush state id push) := valid

theorem CriticalRouting.emitControl {state : Connection} (valid : CriticalRouting state)
    (frame : Frame) : CriticalRouting (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem CriticalRouting.abandon {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) : CriticalRouting (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · apply valid.putStream
      exact valid id row found

theorem CriticalRouting.cancelStream {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (error : Error) (known : Bool := false) :
    CriticalRouting (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    dsimp only
    apply CriticalRouting.emit
    have changed := (valid.putStream id
      { row with
        receivingOpen := false
        sendingOpen := false
        pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      (CriticalRow.closed _ _ _ rfl)).abandon c id
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem CriticalRouting.faultResult {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (fault : Fault) (escalate : Bool) :
    CriticalRouting (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid.connectionError _
  · exact valid.cancelStream c id _

theorem CriticalRouting.oversizedHeaders {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (row : Stream) :
    CriticalRouting (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · dsimp only
    apply CriticalRouting.emit
    apply CriticalRouting.abandon
    apply valid.putStream
    exact CriticalRow.closed _ _ _ rfl
  · exact valid.cancelStream c id .message

theorem CriticalRouting.messageData {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (row : Stream) (bytes : Bytes)
    (routing : CriticalRow state id row) :
    CriticalRouting (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid.connectionError .frameUnexpected
    · dsimp only
      split
      · exact valid.cancelStream c id .message
      · apply valid.putStream
        exact routing

theorem CriticalRouting.messageHeaders {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool)
    (routing : CriticalRow state id row) :
    CriticalRouting (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders c id row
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
                exact routing
        · split
          · apply valid.putStream
            exact routing
          · exact valid.cancelStream c id .message
      · split
        · apply valid.putStream
          exact routing
        · exact valid.cancelStream c id .message
      · exact valid.connectionError .frameUnexpected

theorem CriticalRouting.encoderPointer {state : Connection} (valid : CriticalRouting state)
    (id : Nat) (empty : state.peerEncoder = none) :
    CriticalRouting { state with peerEncoder := some id } := by
  intro other row found open_
  obtain ⟨encoder, decoder, control⟩ := valid other row found open_
  constructor
  · intro kind
    have same := encoder kind
    simp [empty] at same
  · exact ⟨decoder, control⟩

theorem CriticalRouting.decoderPointer {state : Connection} (valid : CriticalRouting state)
    (id : Nat) (empty : state.peerDecoder = none) :
    CriticalRouting { state with peerDecoder := some id } := by
  intro other row found open_
  obtain ⟨encoder, decoder, control⟩ := valid other row found open_
  refine ⟨encoder, ?_, control⟩
  intro kind
  have same := decoder kind
  simp [empty] at same

theorem CriticalRouting.controlPointer {state : Connection} (valid : CriticalRouting state)
    (id : Nat) (empty : state.peerControl = none) :
    CriticalRouting { state with peerControl := some id } := by
  intro other row found open_
  obtain ⟨encoder, decoder, control⟩ := valid other row found open_
  refine ⟨encoder, decoder, ?_⟩
  intro kind
  have same := control kind
  simp [empty] at same

#print axioms initial_critical_routing
#print axioms CriticalRouting.messageHeaders
#print axioms CriticalRouting.encoderPointer
#print axioms CriticalRouting.decoderPointer
#print axioms CriticalRouting.controlPointer

end Http3Engine.Refinement

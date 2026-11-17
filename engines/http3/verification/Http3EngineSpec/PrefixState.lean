import Http3EngineSpec

namespace Http3Engine.Refinement

variable {c : Config}

/-- A retained prefix is interpreted using its own insertion-count snapshot,
not the potentially newer decoder table. Only live receive directions can
resume a section. RFC 9204 sections 2.2.1 and 4.5.1. -/
def PendingPrefix (c : Config) : Pending → Prop
  | .required count => Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
      count.arrival count.encoded = some count.required
  | .started head => PrefixValid (settingsValues c.localSettings).table head.arrival (head.section [])
  | .frame frame => ∀ sec, frame.sec = some sec →
      ∃ arrival, PrefixValid (settingsValues c.localSettings).table arrival sec
  | .finish => True

def PrefixRow (c : Config) (_state : Connection) (_id : Nat) (row : Stream) : Prop :=
  row.receivingOpen = true → ∀ pending ∈ row.pending, PendingPrefix c pending

def PrefixState (c : Config) (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → PrefixRow c state id row

theorem initial_prefix_state (n : Negotiated) : PrefixState c (initial c n) := by
  simp [PrefixState, initial]

theorem PrefixRow.closed (state : Connection) (id : Nat) (row : Stream)
    (closed : row.receivingOpen = false) : PrefixRow c state id row := by
  simp [PrefixRow, closed]

theorem PrefixRow.empty (state : Connection) (id : Nat) (row : Stream)
    (empty : row.pending = []) : PrefixRow c state id row := by
  simp [PrefixRow, empty]

theorem PrefixState.putStream {state : Connection} (valid : PrefixState c state)
    (id : Nat) (row : Stream) (routing : PrefixRow c state id row) :
    PrefixState c (Http3Engine.putStream state id row) := by
  intro other present found
  simp only [Http3Engine.putStream] at found
  split at found
  · rename_i same
    subst other
    cases found
    exact routing
  · exact valid other present found

theorem PrefixState.emit {state : Connection} (valid : PrefixState c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    PrefixState c (Http3Engine.emit state lower upper) := valid

theorem PrefixState.connectionError {state : Connection} (valid : PrefixState c state)
    (error : Error) : PrefixState c (Http3Engine.connectionError state error) := valid

theorem PrefixState.putPush {state : Connection} (valid : PrefixState c state)
    (id : Nat) (push : Push) : PrefixState c (Http3Engine.putPush state id push) := valid

theorem PrefixState.emitControl {state : Connection} (valid : PrefixState c state)
    (frame : Frame) : PrefixState c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem PrefixState.abandon {state : Connection} (valid : PrefixState c state)
    (id : Nat) : PrefixState c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · apply valid.putStream
      exact valid id row found

theorem PrefixState.cancelStream {state : Connection} (valid : PrefixState c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    PrefixState c (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    dsimp only
    apply PrefixState.emit
    have changed := (valid.putStream id
      { row with
        receivingOpen := false
        sendingOpen := false
        pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      (PrefixRow.closed _ _ _ rfl)).abandon id
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem PrefixState.faultResult {state : Connection} (valid : PrefixState c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    PrefixState c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid.connectionError _
  · exact valid.cancelStream id _

theorem PrefixState.oversizedHeaders {state : Connection} (valid : PrefixState c state)
    (id : Nat) (row : Stream) :
    PrefixState c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · dsimp only
    apply PrefixState.emit
    apply PrefixState.abandon
    apply valid.putStream
    exact PrefixRow.closed _ _ _ rfl
  · exact valid.cancelStream id .message

theorem PrefixState.messageData {state : Connection} (valid : PrefixState c state)
    (id : Nat) (row : Stream) (bytes : Bytes)
    (routing : PrefixRow c state id row) :
    PrefixState c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid.connectionError .frameUnexpected
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · apply valid.putStream
        exact routing

theorem PrefixState.messageHeaders {state : Connection} (valid : PrefixState c state)
    (id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool)
    (routing : PrefixRow c state id row) :
    PrefixState c (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders id row
  · split
    · exact valid.connectionError .frameUnexpected
    · split
      · split
        · split
          · exact valid.cancelStream id .message
          · split
            · exact valid.cancelStream id .message
            · split
              · exact valid
              · apply valid.putStream
                exact routing
        · split
          · apply valid.putStream
            exact routing
          · exact valid.cancelStream id .message
      · split
        · apply valid.putStream
          exact routing
        · exact valid.cancelStream id .message
      · exact valid.connectionError .frameUnexpected

theorem PrefixState.encoderPointer {state : Connection} (valid : PrefixState c state)
    (id : Nat) (_empty : state.peerEncoder = none) :
    PrefixState c { state with peerEncoder := some id } := valid

theorem PrefixState.decoderPointer {state : Connection} (valid : PrefixState c state)
    (id : Nat) (_empty : state.peerDecoder = none) :
    PrefixState c { state with peerDecoder := some id } := valid

theorem PrefixState.controlPointer {state : Connection} (valid : PrefixState c state)
    (id : Nat) (_empty : state.peerControl = none) :
    PrefixState c { state with peerControl := some id } := valid

#print axioms initial_prefix_state
#print axioms PrefixState.messageHeaders
#print axioms PrefixState.encoderPointer
#print axioms PrefixState.decoderPointer
#print axioms PrefixState.controlPointer

end Http3Engine.Refinement

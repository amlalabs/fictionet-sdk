import Http3EngineSpec.FramePayload

namespace Http3Engine.Refinement

variable {c : Config}

def PendingField : Frame → Prop
  | .headers _ => True
  | .pushPromise push _ => VarInt push
  | _ => False

/-- A stream owns at most one semantic field frame and its following FIN.
The two incremental prefix stages are exclusive and retain a wire-sized
push identity. DATA and extension bytes remain with the provider. -/
inductive PendingOrder : List Pending → Prop where
  | empty : PendingOrder []
  | required (count : RequiredSection) (wire : ∀ push, count.push = some push → VarInt push) :
      PendingOrder [.required count]
  | started (head : StartedSection) (wire : ∀ push, head.push = some push → VarInt push) :
      PendingOrder [.started head]
  | frame (frame : Frame) (field : PendingField frame) : PendingOrder [.frame frame]
  | frameFinish (frame : Frame) (field : PendingField frame) : PendingOrder [.frame frame, .finish]
  | finish : PendingOrder [.finish]

def PendingRow (row : Stream) : Prop :=
  PendingOrder row.pending ∧ (row.pending ≠ [] → row.receivingOpen = true ∧
    (row.kind = .request ∨ ∃ push, row.kind = .push push))

def PendingState (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → PendingRow row

theorem PendingRow.empty (row : Stream) (empty : row.pending = []) : PendingRow row := by
  rw [PendingRow, empty]
  exact ⟨.empty, by simp⟩

theorem PendingRow.install (row : Stream) (items : List Pending)
    (order : PendingOrder items) (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    PendingRow { row with pending := items } := ⟨order, fun _ => ⟨live, message⟩⟩

theorem PendingOrder.tail {first : Pending} {rest : List Pending}
    (order : PendingOrder (first :: rest)) : PendingOrder rest := by
  cases order <;> first | exact .empty | exact .finish

theorem PendingRow.tail {row : Stream} (valid : PendingRow row)
    {first : Pending} {rest : List Pending} (held : row.pending = first :: rest) :
    PendingRow { row with pending := rest } := by
  have occupied : row.pending ≠ [] := by simp [held]
  exact PendingRow.install row rest (held ▸ valid.1).tail (valid.2 occupied).1 (valid.2 occupied).2

theorem PendingOrder.finish_last {rest : List Pending} (order : PendingOrder (.finish :: rest)) : rest = [] := by
  cases order
  rfl

theorem PendingRow.closed_empty {row : Stream} (valid : PendingRow row)
    (closed : row.receivingOpen = false) : row.pending = [] := by
  by_contra occupied
  have live := (valid.2 occupied).1
  simp [closed] at live

theorem PendingRow.nonmessage_empty {row : Stream} (valid : PendingRow row)
    (other : ¬ (row.kind = .request ∨ ∃ push, row.kind = .push push)) : row.pending = [] := by
  by_contra occupied
  exact other (valid.2 occupied).2

theorem PendingState.initial (c : Config) (negotiated : Negotiated) :
    PendingState (initial c negotiated) := by simp [PendingState, Http3Engine.initial]

theorem PendingState.putStream {state : Connection} (valid : PendingState state)
    (id : Nat) (row : Stream) (pending : PendingRow row) :
    PendingState (Http3Engine.putStream state id row) := by
  intro other saved found
  simp only [Http3Engine.putStream] at found
  split at found
  · cases found
    exact pending
  · exact valid other saved found

theorem PendingState.putPush {state : Connection} (valid : PendingState state)
    (id : Nat) (push : Push) : PendingState (Http3Engine.putPush state id push) := valid

theorem PendingState.emit {state : Connection} (valid : PendingState state)
    (lower : List Lower := []) (upper : List Upper := []) :
    PendingState (Http3Engine.emit state lower upper) := valid

theorem PendingState.connectionError {state : Connection} (valid : PendingState state)
    (error : Error) : PendingState (Http3Engine.connectionError state error) := valid

theorem PendingState.emitControl {state : Connection} (valid : PendingState state)
    (frame : Frame) : PendingState (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem PendingState.abandon {state : Connection} (valid : PendingState state)
    (id : Nat) : PendingState (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.putStream id _ (valid id row found)

theorem PendingState.cancelStream {state : Connection} (valid : PendingState state)
    (id : Nat) (error : Error) (known : Bool := false) :
    PendingState (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    have changed := (valid.putStream id
      { row with
        receivingOpen := false
        sendingOpen := false
        pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      (PendingRow.empty _ rfl)).abandon (c := c) id
    dsimp only
    apply PendingState.emit
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem PendingState.faultResult {state : Connection} (valid : PendingState state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    PendingState (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem PendingState.oversizedHeaders {state : Connection} (valid : PendingState state)
    (id : Nat) (row : Stream) : PendingState (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply PendingState.emit
    apply PendingState.abandon
    exact valid.putStream id _ (PendingRow.empty _ rfl)
  · exact valid.cancelStream id .message

theorem PendingState.messageData {state : Connection} (valid : PendingState state)
    (id : Nat) (row : Stream) (bytes : Bytes)
    (routing : PendingRow row) :
    PendingState (Http3Engine.messageData c state id row bytes) := by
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

theorem PendingState.messageHeaders {state : Connection} (valid : PendingState state)
    (id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool)
    (routing : PendingRow row) :
    PendingState (Http3Engine.messageHeaders c state id row raw repair) := by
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

theorem PendingState.encoderPointer {state : Connection} (valid : PendingState state)
    (id : Nat) (_empty : state.peerEncoder = none) :
    PendingState { state with peerEncoder := some id } := valid

theorem PendingState.decoderPointer {state : Connection} (valid : PendingState state)
    (id : Nat) (_empty : state.peerDecoder = none) :
    PendingState { state with peerDecoder := some id } := valid

theorem PendingState.controlPointer {state : Connection} (valid : PendingState state)
    (id : Nat) (_empty : state.peerControl = none) :
    PendingState { state with peerControl := some id } := valid


#print axioms PendingOrder.finish_last
#print axioms PendingState.initial
#print axioms PendingState.cancelStream
#print axioms PendingState.messageHeaders

end Http3Engine.Refinement

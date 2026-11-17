import Http3EngineSpec

namespace Http3Engine.Refinement

/-- A client's incoming unidirectional prefix and push rows never have a
local sending direction. Local push creation is a server-only operation. -/
def ClientPushRow (c : Config) (row : Stream) : Prop :=
  c.role = .client →
    (row.kind = .prefix ∨ row.kind = .pushPrefix ∨ ∃ push, row.kind = .push push) →
      row.sendingOpen = false

def PushDirection (c : Config) (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → ClientPushRow c row

theorem initial_push_direction (c : Config) (negotiated : Negotiated) :
    PushDirection c (initial c negotiated) := by simp [PushDirection, initial]

theorem ClientPushRow.closed (c : Config) (row : Stream) (closed : row.sendingOpen = false) :
    ClientPushRow c row := by simp [ClientPushRow, closed]

theorem PushDirection.putStream {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.putStream state id row) := by
  intro other present found
  simp only [Http3Engine.putStream] at found
  split at found
  · rename_i same
    subst other
    cases found
    exact direction
  · exact valid other present found

theorem PushDirection.emit {c : Config} {state : Connection} (valid : PushDirection c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    PushDirection c (Http3Engine.emit state lower upper) := valid

theorem PushDirection.putPush {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (push : Push) : PushDirection c (Http3Engine.putPush state id push) := valid

theorem PushDirection.emitControl {c : Config} {state : Connection} (valid : PushDirection c state)
    (frame : Frame) : PushDirection c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem PushDirection.abandon {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) : PushDirection c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.putStream _ _ (valid id row found)

theorem PushDirection.cancelStream {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    PushDirection c (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    dsimp only
    apply PushDirection.emit
    have changed := (valid.putStream id
      { row with
        receivingOpen := false, sendingOpen := false, pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      (ClientPushRow.closed _ _ rfl)).abandon id
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem PushDirection.faultResult {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    PushDirection c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem PushDirection.oversizedHeaders {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) : PushDirection c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · rename_i server
    apply PushDirection.emit
    apply PushDirection.abandon
    apply valid.putStream
    intro client _
    simp [client] at server
  · exact valid.cancelStream id .message

theorem PushDirection.messageData {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) (bytes : Bytes) (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · exact valid.putStream _ _ direction

theorem PushDirection.messageHeaders {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool) (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · split
      · split
        · split
          · exact valid.cancelStream id .message
          · split
            · exact valid.cancelStream id .message
            · split
              · exact valid
              · exact valid.putStream _ _ direction
        · split
          · exact valid.putStream _ _ direction
          · exact valid.cancelStream id .message
      · split
        · exact valid.putStream _ _ direction
        · exact valid.cancelStream id .message
      · exact valid

theorem PushDirection.fold {c : Config} {state : Connection} (valid : PushDirection c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, PushDirection c next → PushDirection c (step next id)) :
    PushDirection c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

#print axioms initial_push_direction
#print axioms PushDirection.cancelStream
#print axioms PushDirection.messageHeaders

end Http3Engine.Refinement

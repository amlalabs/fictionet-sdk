import Http3EngineSpec.PushDirectionRun
import Http3EngineSpec.ReceivingFinish

namespace Http3Engine.Refinement

/-- Retained delivered flags and discarded permissions are backed by a
completion in this connection epoch. The history is built from real steps. -/
def DeliveredBy (known : Nat → Nat → Prop) (state : Connection) : Prop :=
  (∀ push previous, state.pushes push = some previous →
    previous.delivered = true → known state.epoch push) ∧
  (∀ push, DiscardedPush state push → known state.epoch push)

theorem DeliveredBy.delivered {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) : ∀ push previous, state.pushes push = some previous →
    previous.delivered = true → known state.epoch push := valid.1

theorem DeliveredBy.discarded {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) : ∀ push, DiscardedPush state push → known state.epoch push := valid.2

def FinishablePush (row : Stream) (push : Nat) : Prop :=
  row.kind = .push push ∧ row.receivingOpen = true ∧ row.receiving.phase ≠ .initial ∧
    (row.receiving.phase = .body → LengthComplete row row.receiving)

def ImmediatePushFinish (state : Connection) (id push : Nat) : Prop :=
  ∃ row, state.streams id = some row ∧ row.pending = [] ∧ FinishablePush row push

def ResumedPushFinish (state : Connection) (id push : Nat) : Prop :=
  ∃ row rest, state.streams id = some row ∧ row.pending = .finish :: rest ∧
    DependenciesPresent state row ∧ PushReady state row ∧ FinishablePush row push

theorem initial_delivered_by (c : Config) (negotiated : Negotiated) (known : Nat → Nat → Prop) :
    DeliveredBy known (initial c negotiated) := by
  constructor
  · simp [initial]
  · simp [DiscardedPush, grantedPushes, initial]

theorem DeliveredBy.mono {first next : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy first state) (extend : ∀ epoch push, first epoch push → next epoch push) :
    DeliveredBy next state := by
  constructor
  · intro push previous found delivered
    exact extend _ _ (valid.delivered push previous found delivered)
  · intro push discarded
    exact extend _ _ (valid.discarded push discarded)

theorem DeliveredBy.putStream {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (id : Nat) (row : Stream) :
    DeliveredBy known (Http3Engine.putStream state id row) := valid

theorem DeliveredBy.emit {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (lower : List Lower := []) (upper : List Upper := []) :
    DeliveredBy known (Http3Engine.emit state lower upper) := valid

theorem DeliveredBy.putPush {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (push : Nat) (row : Push)
    (proved : row.delivered = true → known state.epoch push) :
    DeliveredBy known (Http3Engine.putPush state push row) := by
  constructor
  · intro other previous found delivered
    simp only [Http3Engine.putPush] at found
    split at found
    · rename_i equal
      subst other
      cases found
      exact proved delivered
    · exact valid.delivered other previous found delivered
  · exact valid.discarded

theorem DeliveredBy.default {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (push : Nat)
    (delivered : ((state.pushes push).getD { firstSeen := state.now }).delivered = true) :
    known state.epoch push := by
  cases found : state.pushes push with
  | none => simp [found] at delivered
  | some previous => exact valid.delivered push previous found (by simpa [found] using delivered)

theorem DeliveredBy.putDefault {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (push : Nat) (row : Push)
    (same : row.delivered = ((state.pushes push).getD { firstSeen := state.now }).delivered) :
    DeliveredBy known (Http3Engine.putPush state push row) := by
  apply valid.putPush
  intro delivered
  exact valid.default push (same ▸ delivered)

theorem DeliveredBy.putSame {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (push : Nat) (old row : Push)
    (found : state.pushes push = some old) (same : row.delivered = old.delivered) :
    DeliveredBy known (Http3Engine.putPush state push row) :=
  valid.putPush push row (fun delivered => valid.delivered push old found (same ▸ delivered))

theorem DeliveredBy.emitControl {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (frame : Frame) :
    DeliveredBy known (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem DeliveredBy.abandon {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) :
    DeliveredBy known (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · split <;> exact valid

theorem DeliveredBy.cancelStream {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (error : Error) (processed : Bool := false) :
    DeliveredBy known (Http3Engine.cancelStream c state id error processed) := by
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
           then Error.requestCancelled else error) == .requestRejected) }).abandon c id
    dsimp only
    apply DeliveredBy.emit
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split
    · exact changed
    · rename_i previous located
      exact changed.putSame _ previous _ located rfl

theorem DeliveredBy.faultResult {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (fault : Fault) (escalate : Bool) :
    DeliveredBy known (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream c id _

theorem DeliveredBy.oversizedHeaders {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (row : Stream) :
    DeliveredBy known (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply DeliveredBy.emit
    apply DeliveredBy.abandon
    exact valid
  · exact valid.cancelStream c id .message

theorem DeliveredBy.messageData {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (row : Stream) (bytes : Bytes) :
    DeliveredBy known (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream c id .message
      · exact valid

theorem DeliveredBy.messageHeaders {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (row : Stream)
    (raw : List FieldLine) (repair : Bool) :
    DeliveredBy known (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders c id row
  · split
    · exact valid
    · split
      · split
        · split
          · exact valid.cancelStream c id .message
          · split
            · exact valid.cancelStream c id .message
            · split <;> exact valid
        · split
          · exact valid
          · exact valid.cancelStream c id .message
      · split
        · exact valid
        · exact valid.cancelStream c id .message
      · exact valid

theorem DeliveredBy.fold {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, DeliveredBy known next → DeliveredBy known (step next id)) :
    DeliveredBy known (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

#print axioms initial_delivered_by
#print axioms DeliveredBy.putDefault
#print axioms DeliveredBy.cancelStream
#print axioms DeliveredBy.messageHeaders

end Http3Engine.Refinement

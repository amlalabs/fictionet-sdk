import Http3EngineSpec.PendingStateLifecycle
import Http3EngineSpec.PendingStateControl

namespace Http3Engine.Refinement

variable {c : Config}

theorem PendingState.sendRequest {state : Connection} (valid : PendingState state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    PendingState (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PendingState.emit
  apply PendingState.afterSendSection
  apply PendingState.putStream valid
  exact PendingRow.empty _ rfl

theorem PendingState.headersOutput {state : Connection} (valid : PendingState state)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper)
    (routing : PendingRow row) :
    PendingState (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row routing).afterSendSection id sec

theorem PendingState.sendHeaders {state next : Connection} (valid : PendingState state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PendingState next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.sendHeaders, found] at admitted
  | some row =>
    have routing := valid id row found
    simp only [Http3Engine.sendHeaders, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases phase : row.sending.phase with
      | initial =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · cases parsed : (values fields ":status").head?.bind decimal with
          | none => simp [parsed] at admitted
          | some status =>
            simp only [parsed, Option.bind_some] at admitted
            split at admitted
            · cases admitted
            · split at admitted
              · cases admitted
              · cases admitted
                apply valid.headersOutput
                exact routing
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            apply valid.headersOutput
            exact routing
      | trailers | finished | abandoned => simp [phase] at admitted

theorem PendingState.sendData {state next : Connection} (valid : PendingState state)
    {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : PendingState next := by
  classical
  unfold Http3Engine.sendData at admitted
  split at admitted
  · cases admitted
  · cases found : state.streams id with
    | none => simp [found] at admitted
    | some row =>
      have routing := valid id row found
      simp only [found, Option.bind_eq_bind, Option.bind_some] at admitted
      split at admitted
      · cases admitted
      · split at admitted
        · cases admitted
        · cases admitted
          apply valid.putStream
          exact routing

theorem PendingState.finishSending {state next : Connection} (valid : PendingState state)
    {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : PendingState next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    have routing := valid id row found
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PendingState.emit
      split
      · split <;> apply valid.putStream <;> exact routing
      · apply valid.putStream
        exact routing

theorem PendingState.openPush {state : Connection} (valid : PendingState state)
    (id push : Nat) : PendingState (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply PendingState.putStream valid
  exact PendingRow.empty _ rfl

theorem PendingState.sendPromise {state : Connection} (valid : PendingState state)
    (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    PendingState (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply PendingState.afterSendSection
  exact valid

theorem PendingState.increasePush {state : Connection} (valid : PendingState state)
    (push : Nat) : PendingState (Http3Engine.increasePush state push) := valid

theorem PendingState.cancelPush {state : Connection} (valid : PendingState state)
    (push : Nat) : PendingState (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply PendingState.cancelStream
    exact valid

theorem PendingState.sendGoaway {state : Connection} (valid : PendingState state)
    (bound : Nat) : PendingState (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : PendingState (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    PendingState.emitControl (state := { state with sentGoaway := some bound }) valid _
  unfold Http3Engine.sendGoaway
  split
  · apply announced.fold
    intro next push holds
    split
    · exact holds.rejectPush push
    · exact holds
  · apply announced.fold
    intro next id holds
    split
    · split
      · exact holds.cancelStream id .requestRejected true
      · exact holds
    · exact holds

theorem PendingState.stopReading {state next : Connection} (valid : PendingState state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    PendingState next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PendingState.abandon
      apply valid.putStream
      exact PendingRow.empty _ rfl

theorem PendingState.encodeInstruction {state : Connection} (valid : PendingState state)
    (instruction : EncoderInstr) (table : Table) :
    PendingState (Http3Engine.encodeInstruction state instruction table) := valid

theorem PendingState.openUnknown {state : Connection} (valid : PendingState state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    PendingState (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply PendingState.putStream valid
  exact PendingRow.empty _ rfl

#print axioms PendingState.sendRequest
#print axioms PendingState.sendHeaders
#print axioms PendingState.sendGoaway

end Http3Engine.Refinement

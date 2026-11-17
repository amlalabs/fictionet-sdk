import Http3EngineSpec.ReceivingLifecycle
import Http3EngineSpec.ReceivingControl

namespace Http3Engine.Refinement

theorem ReceivingState.sendRequest {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    ReceivingState (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply ReceivingState.emit
  apply ReceivingState.afterSendSection
  apply ReceivingState.putStream valid
  exact empty_received_declaration _ rfl

theorem ReceivingState.headersOutput {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (sec : Section) (row : Stream) (upper : List Upper)
    (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row declaration).afterSendSection c id sec

theorem ReceivingState.sendHeaders {state next : Connection} (valid : ReceivingState state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    ReceivingState next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.sendHeaders, found] at admitted
  | some row =>
    have declaration := valid id row found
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
                exact declaration
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            apply valid.headersOutput
            exact declaration
      | trailers | finished | abandoned => simp [phase] at admitted

theorem ReceivingState.sendData {state next : Connection} (valid : ReceivingState state)
    {c : Config} {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : ReceivingState next := by
  classical
  unfold Http3Engine.sendData at admitted
  split at admitted
  · cases admitted
  · cases found : state.streams id with
    | none => simp [found] at admitted
    | some row =>
      have declaration := valid id row found
      simp only [found, Option.bind_eq_bind, Option.bind_some] at admitted
      split at admitted
      · cases admitted
      · split at admitted
        · cases admitted
        · cases admitted
          apply valid.putStream
          exact declaration

theorem ReceivingState.finishSending {state next : Connection} (valid : ReceivingState state)
    {c : Config} {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : ReceivingState next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    have declaration := valid id row found
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply ReceivingState.emit
      split
      · split <;> apply valid.putStream <;> exact declaration
      · apply valid.putStream
        exact declaration

theorem ReceivingState.openPush {state : Connection} (valid : ReceivingState state)
    (id push : Nat) : ReceivingState (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply ReceivingState.putStream valid
  exact empty_received_declaration _ rfl

theorem ReceivingState.sendPromise {state : Connection} (valid : ReceivingState state)
    (c : Config) (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    ReceivingState (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply ReceivingState.afterSendSection
  exact valid

theorem ReceivingState.increasePush {state : Connection} (valid : ReceivingState state)
    (push : Nat) : ReceivingState (Http3Engine.increasePush state push) := valid

theorem ReceivingState.cancelPush {state : Connection} (valid : ReceivingState state)
    (c : Config) (push : Nat) : ReceivingState (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply ReceivingState.cancelStream
    exact valid

theorem ReceivingState.sendGoaway {state : Connection} (valid : ReceivingState state)
    (c : Config) (bound : Nat) : ReceivingState (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : ReceivingState (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    ReceivingState.emitControl (state := { state with sentGoaway := some bound }) valid _
  unfold Http3Engine.sendGoaway
  split
  · apply announced.fold
    intro next push holds
    split
    · exact holds.rejectPush c push
    · exact holds
  · apply announced.fold
    intro next id holds
    split
    · split
      · exact holds.cancelStream c id .requestRejected true
      · exact holds
    · exact holds

theorem ReceivingState.stopReading {state next : Connection} (valid : ReceivingState state)
    {c : Config} {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    ReceivingState next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    have declaration := valid id row found
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply ReceivingState.abandon
      apply valid.putStream
      exact declaration

theorem ReceivingState.encodeInstruction {state : Connection} (valid : ReceivingState state)
    (instruction : EncoderInstr) (table : Table) :
    ReceivingState (Http3Engine.encodeInstruction state instruction table) := valid

theorem ReceivingState.openUnknown {state : Connection} (valid : ReceivingState state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    ReceivingState (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply ReceivingState.putStream valid
  exact empty_received_declaration _ rfl

#print axioms ReceivingState.sendRequest
#print axioms ReceivingState.sendHeaders
#print axioms ReceivingState.sendData
#print axioms ReceivingState.sendGoaway

end Http3Engine.Refinement

import Http3EngineSpec.AcceptanceControl

namespace Http3Engine.Refinement

theorem AcceptanceState.sendRequest {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    AcceptanceState floor (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply AcceptanceState.emit
  apply AcceptanceState.afterSendSection
  exact valid

theorem AcceptanceState.headersOutput {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (sec : Section) (row : Stream) (upper : List Upper) :
    AcceptanceState floor (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  ((valid.putStream id row).afterSendSection c id sec).emit _ _

theorem AcceptanceState.sendHeaders {floor : Nat} {state next : Connection} (valid : AcceptanceState floor state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    AcceptanceState floor next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.sendHeaders, found] at admitted
  | some row =>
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
                exact valid.headersOutput _ _ _ _ _
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact valid.headersOutput _ _ _ _ _
      | trailers | finished | abandoned => simp [phase] at admitted

theorem AcceptanceState.sendData {floor : Nat} {state next : Connection} (valid : AcceptanceState floor state)
    {c : Config} {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : AcceptanceState floor next := by
  classical
  unfold Http3Engine.sendData at admitted
  split at admitted
  · cases admitted
  · cases found : state.streams id with
    | none => simp [found] at admitted
    | some row =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at admitted
      split at admitted
      · cases admitted
      · split at admitted
        · cases admitted
        · cases admitted
          apply AcceptanceState.emit
          exact valid

theorem AcceptanceState.finishSending {floor : Nat} {state next : Connection} (valid : AcceptanceState floor state)
    {c : Config} {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : AcceptanceState floor next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply AcceptanceState.emit
      split
      · split <;> exact valid
      · exact valid

theorem AcceptanceState.openPush {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (id push : Nat) : AcceptanceState floor (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply AcceptanceState.emit
  exact valid

theorem AcceptanceState.sendPromise {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    AcceptanceState floor (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply AcceptanceState.emit
  apply AcceptanceState.afterSendSection
  exact valid

theorem AcceptanceState.increasePush {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (push : Nat) : AcceptanceState floor (Http3Engine.increasePush state push) := by
  apply AcceptanceState.emit
  exact valid

theorem AcceptanceState.cancelPush {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (push : Nat) : AcceptanceState floor (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · apply AcceptanceState.emit
    exact valid
  · apply AcceptanceState.cancelStream
    apply AcceptanceState.emit
    exact valid

theorem AcceptanceState.sendGoaway {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (bound : Nat) : AcceptanceState floor (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : AcceptanceState floor (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    AcceptanceState.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem AcceptanceState.stopReading {floor : Nat} {state next : Connection} (valid : AcceptanceState floor state)
    {c : Config} {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    AcceptanceState floor next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply AcceptanceState.emit
      apply AcceptanceState.abandon
      exact valid

theorem AcceptanceState.encodeInstruction {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (instruction : EncoderInstr) (table : Table) :
    AcceptanceState floor (Http3Engine.encodeInstruction state instruction table) := by
  apply AcceptanceState.emit
  exact valid

theorem AcceptanceState.openUnknown {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    AcceptanceState floor (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply AcceptanceState.emit
  exact valid

#print axioms AcceptanceState.sendRequest
#print axioms AcceptanceState.sendHeaders
#print axioms AcceptanceState.sendData
#print axioms AcceptanceState.sendGoaway

end Http3Engine.Refinement

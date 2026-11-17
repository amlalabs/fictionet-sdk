import Http3EngineSpec.CriticalRoutingLifecycle
import Http3EngineSpec.CriticalRoutingControl

namespace Http3Engine.Refinement

theorem CriticalRouting.sendRequest {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    CriticalRouting (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply CriticalRouting.emit
  apply CriticalRouting.afterSendSection
  apply CriticalRouting.putStream valid
  simp [CriticalRow]

theorem CriticalRouting.headersOutput {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (sec : Section) (row : Stream) (upper : List Upper)
    (routing : CriticalRow state id row) :
    CriticalRouting (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row routing).afterSendSection c id sec

theorem CriticalRouting.sendHeaders {state next : Connection} (valid : CriticalRouting state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    CriticalRouting next := by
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

theorem CriticalRouting.sendData {state next : Connection} (valid : CriticalRouting state)
    {c : Config} {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : CriticalRouting next := by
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

theorem CriticalRouting.finishSending {state next : Connection} (valid : CriticalRouting state)
    {c : Config} {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : CriticalRouting next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    have routing := valid id row found
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply CriticalRouting.emit
      split
      · split <;> apply valid.putStream <;> exact routing
      · apply valid.putStream
        exact routing

theorem CriticalRouting.openPush {state : Connection} (valid : CriticalRouting state)
    (id push : Nat) : CriticalRouting (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply CriticalRouting.putStream valid
  simp [CriticalRow]

theorem CriticalRouting.sendPromise {state : Connection} (valid : CriticalRouting state)
    (c : Config) (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    CriticalRouting (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply CriticalRouting.afterSendSection
  exact valid

theorem CriticalRouting.increasePush {state : Connection} (valid : CriticalRouting state)
    (push : Nat) : CriticalRouting (Http3Engine.increasePush state push) := valid

theorem CriticalRouting.cancelPush {state : Connection} (valid : CriticalRouting state)
    (c : Config) (push : Nat) : CriticalRouting (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply CriticalRouting.cancelStream
    exact valid

theorem CriticalRouting.sendGoaway {state : Connection} (valid : CriticalRouting state)
    (c : Config) (bound : Nat) : CriticalRouting (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : CriticalRouting (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    CriticalRouting.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem CriticalRouting.stopReading {state next : Connection} (valid : CriticalRouting state)
    {c : Config} {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    CriticalRouting next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply CriticalRouting.abandon
      apply valid.putStream
      exact CriticalRow.closed _ _ _ rfl

theorem CriticalRouting.encodeInstruction {state : Connection} (valid : CriticalRouting state)
    (instruction : EncoderInstr) (table : Table) :
    CriticalRouting (Http3Engine.encodeInstruction state instruction table) := valid

theorem CriticalRouting.openUnknown {state : Connection} (valid : CriticalRouting state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    CriticalRouting (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply CriticalRouting.putStream valid
  simp [CriticalRow]

#print axioms CriticalRouting.sendRequest
#print axioms CriticalRouting.sendHeaders
#print axioms CriticalRouting.sendGoaway

end Http3Engine.Refinement

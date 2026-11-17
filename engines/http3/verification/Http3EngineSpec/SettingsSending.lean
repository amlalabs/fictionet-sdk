import Http3EngineSpec.SettingsLifecycle
import Http3EngineSpec.SettingsInput

namespace Http3Engine.Refinement

theorem SettingsState.sendRequest {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    SettingsState c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply SettingsState.emit
  apply SettingsState.afterSendSection
  exact valid

theorem SettingsState.headersOutput {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper)
    :
    SettingsState c (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row).afterSendSection id sec

theorem SettingsState.sendHeaders {c : Config} {state next : Connection} (valid : SettingsState c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    SettingsState c next := by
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
                exact valid.headersOutput _ _ _ _
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact valid.headersOutput _ _ _ _
      | trailers | finished | abandoned => simp [phase] at admitted

theorem SettingsState.sendData {c : Config} {state next : Connection} (valid : SettingsState c state)
    {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : SettingsState c next := by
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
          exact valid

theorem SettingsState.finishSending {c : Config} {state next : Connection} (valid : SettingsState c state)
    {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : SettingsState c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply SettingsState.emit
      split
      · split <;> exact valid
      · exact valid

theorem SettingsState.openPush {c : Config} {state : Connection} (valid : SettingsState c state)
    (id push : Nat) : SettingsState c (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  exact valid

theorem SettingsState.sendPromise {c : Config} {state : Connection} (valid : SettingsState c state)
    (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    SettingsState c (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply SettingsState.afterSendSection
  exact valid

theorem SettingsState.increasePush {c : Config} {state : Connection} (valid : SettingsState c state)
    (push : Nat) : SettingsState c (Http3Engine.increasePush state push) := valid

theorem SettingsState.cancelPush {c : Config} {state : Connection} (valid : SettingsState c state)
    (push : Nat) : SettingsState c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply SettingsState.cancelStream
    exact valid

theorem SettingsState.sendGoaway {c : Config} {state : Connection} (valid : SettingsState c state)
    (bound : Nat) : SettingsState c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : SettingsState c (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    SettingsState.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem SettingsState.stopReading {c : Config} {state next : Connection} (valid : SettingsState c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    SettingsState c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply SettingsState.abandon
      exact valid

theorem SettingsState.encodeInstruction {c : Config} {state : Connection} (valid : SettingsState c state)
    (instruction : EncoderInstr) (table : Table) :
    SettingsState c (Http3Engine.encodeInstruction state instruction table) := valid

theorem SettingsState.openUnknown {c : Config} {state : Connection} (valid : SettingsState c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    SettingsState c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  exact valid

#print axioms SettingsState.sendRequest
#print axioms SettingsState.sendHeaders
#print axioms SettingsState.sendData
#print axioms SettingsState.sendGoaway

end Http3Engine.Refinement

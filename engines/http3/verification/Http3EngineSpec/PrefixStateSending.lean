import Http3EngineSpec.PrefixStateLifecycle
import Http3EngineSpec.PrefixStateControl

namespace Http3Engine.Refinement

variable {c : Config}

theorem PrefixState.sendRequest {state : Connection} (valid : PrefixState c state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    PrefixState c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PrefixState.emit
  apply PrefixState.afterSendSection
  apply PrefixState.putStream valid
  simp [PrefixRow]

theorem PrefixState.headersOutput {state : Connection} (valid : PrefixState c state)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper)
    (routing : PrefixRow c state id row) :
    PrefixState c (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row routing).afterSendSection id sec

theorem PrefixState.sendHeaders {state next : Connection} (valid : PrefixState c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PrefixState c next := by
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

theorem PrefixState.sendData {state next : Connection} (valid : PrefixState c state)
    {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : PrefixState c next := by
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

theorem PrefixState.finishSending {state next : Connection} (valid : PrefixState c state)
    {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : PrefixState c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    have routing := valid id row found
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PrefixState.emit
      split
      · split <;> apply valid.putStream <;> exact routing
      · apply valid.putStream
        exact routing

theorem PrefixState.openPush {state : Connection} (valid : PrefixState c state)
    (id push : Nat) : PrefixState c (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply PrefixState.putStream valid
  simp [PrefixRow]

theorem PrefixState.sendPromise {state : Connection} (valid : PrefixState c state)
    (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    PrefixState c (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply PrefixState.afterSendSection
  exact valid

theorem PrefixState.increasePush {state : Connection} (valid : PrefixState c state)
    (push : Nat) : PrefixState c (Http3Engine.increasePush state push) := valid

theorem PrefixState.cancelPush {state : Connection} (valid : PrefixState c state)
    (push : Nat) : PrefixState c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply PrefixState.cancelStream
    exact valid

theorem PrefixState.sendGoaway {state : Connection} (valid : PrefixState c state)
    (bound : Nat) : PrefixState c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : PrefixState c (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    PrefixState.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem PrefixState.stopReading {state next : Connection} (valid : PrefixState c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    PrefixState c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PrefixState.abandon
      apply valid.putStream
      exact PrefixRow.closed _ _ _ rfl

theorem PrefixState.encodeInstruction {state : Connection} (valid : PrefixState c state)
    (instruction : EncoderInstr) (table : Table) :
    PrefixState c (Http3Engine.encodeInstruction state instruction table) := valid

theorem PrefixState.openUnknown {state : Connection} (valid : PrefixState c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    PrefixState c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply PrefixState.putStream valid
  simp [PrefixRow]

#print axioms PrefixState.sendRequest
#print axioms PrefixState.sendHeaders
#print axioms PrefixState.sendGoaway

end Http3Engine.Refinement

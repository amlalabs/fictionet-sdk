import Http3EngineSpec.ResponseLifecycle
import Http3EngineSpec.ResponseControl

namespace Http3Engine.Refinement

theorem ResponseState.sendRequest {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    ResponseState (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply ResponseState.emit
  apply ResponseState.afterSendSection
  apply ResponseState.putStream valid
  exact empty_checked_receiving _ rfl

theorem ResponseState.headersOutput {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (sec : Section) (row : Stream) (upper : List Upper)
    (declaration : CheckedReceiving row) :
    ResponseState (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row declaration).afterSendSection c id sec

theorem ResponseState.sendHeaders {state next : Connection} (valid : ResponseState state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    ResponseState next := by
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
                apply declaration.keep { row with tunnel := row.tunnel || decide (SuccessfulConnect row status) } rfl rfl rfl (fun same => same)
                · intro untunnel
                  exact (Bool.or_eq_false_iff.mp untunnel).1
                · intro connected
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at connected
                  rcases connected with old | fresh
                  · exact declaration.tunnelKind old
                  · exact fresh.1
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

theorem ResponseState.sendData {state next : Connection} (valid : ResponseState state)
    {c : Config} {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : ResponseState next := by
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

theorem ResponseState.finishSending {state next : Connection} (valid : ResponseState state)
    {c : Config} {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : ResponseState next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    have declaration := valid id row found
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply ResponseState.emit
      split
      · split <;> apply valid.putStream <;> exact declaration
      · apply valid.putStream
        exact declaration

theorem ResponseState.openPush {state : Connection} (valid : ResponseState state)
    (id push : Nat) : ResponseState (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply ResponseState.putStream valid
  exact empty_checked_receiving _ rfl

theorem ResponseState.sendPromise {state : Connection} (valid : ResponseState state)
    (c : Config) (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    ResponseState (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply ResponseState.afterSendSection
  exact valid

theorem ResponseState.increasePush {state : Connection} (valid : ResponseState state)
    (push : Nat) : ResponseState (Http3Engine.increasePush state push) := valid

theorem ResponseState.cancelPush {state : Connection} (valid : ResponseState state)
    (c : Config) (push : Nat) : ResponseState (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply ResponseState.cancelStream
    exact valid

theorem ResponseState.sendGoaway {state : Connection} (valid : ResponseState state)
    (c : Config) (bound : Nat) : ResponseState (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : ResponseState (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    ResponseState.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem ResponseState.stopReading {state next : Connection} (valid : ResponseState state)
    {c : Config} {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    ResponseState next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    have declaration := valid id row found
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply ResponseState.abandon
      apply valid.putStream
      exact declaration.shut

theorem ResponseState.encodeInstruction {state : Connection} (valid : ResponseState state)
    (instruction : EncoderInstr) (table : Table) :
    ResponseState (Http3Engine.encodeInstruction state instruction table) := valid

theorem ResponseState.openUnknown {state : Connection} (valid : ResponseState state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    ResponseState (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply ResponseState.putStream valid
  exact empty_checked_receiving _ rfl

#print axioms ResponseState.sendRequest
#print axioms ResponseState.sendHeaders
#print axioms ResponseState.sendData
#print axioms ResponseState.sendGoaway

end Http3Engine.Refinement

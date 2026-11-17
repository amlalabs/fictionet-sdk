import Http3EngineSpec.PushDirectionLifecycle
import Http3EngineSpec.PushDirectionControl

namespace Http3Engine.Refinement

theorem PushDirection.sendRequest {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    PushDirection c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PushDirection.emit
  apply PushDirection.afterSendSection
  apply valid.putStream
  simp [ClientPushRow]

theorem PushDirection.headersOutput {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper) (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row direction).afterSendSection id sec

theorem PushDirection.sendHeaders {c : Config} {state next : Connection} (valid : PushDirection c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PushDirection c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.sendHeaders, found] at admitted
  | some row =>
    have direction := valid id row found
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
                exact valid.headersOutput _ _ _ _ direction
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact valid.headersOutput _ _ _ _ direction
      | trailers | finished | abandoned => simp [phase] at admitted

theorem PushDirection.sendData {c : Config} {state next : Connection} (valid : PushDirection c state)
    {id : Nat} {bytes : Bytes} (admitted : Http3Engine.sendData c state id bytes = some next) :
    PushDirection c next := by
  classical
  unfold Http3Engine.sendData at admitted
  split at admitted
  · cases admitted
  · cases found : state.streams id with
    | none => simp [found] at admitted
    | some row =>
      have direction := valid id row found
      simp only [found, Option.bind_eq_bind, Option.bind_some] at admitted
      split at admitted
      · cases admitted
      · split at admitted
        · cases admitted
        · cases admitted
          exact valid.putStream _ _ direction

theorem PushDirection.finishSending {c : Config} {state next : Connection} (valid : PushDirection c state)
    {id : Nat} {expected : Bool} (admitted : Http3Engine.finishSending c state id expected = some next) :
    PushDirection c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PushDirection.emit
      split
      · split <;> exact valid.putStream _ _ (ClientPushRow.closed _ _ rfl)
      · exact valid.putStream _ _ (ClientPushRow.closed _ _ rfl)

theorem PushDirection.openPush {c : Config} {state : Connection} (valid : PushDirection c state)
    (id push : Nat) (server : c.role = .server) : PushDirection c (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply PushDirection.putStream valid
  simp [ClientPushRow, server]

theorem PushDirection.sendPromise {c : Config} {state : Connection} (valid : PushDirection c state)
    (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    PushDirection c (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply PushDirection.afterSendSection
  exact valid

theorem PushDirection.cancelPush {c : Config} {state : Connection} (valid : PushDirection c state)
    (push : Nat) : PushDirection c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply PushDirection.cancelStream
    exact valid

theorem PushDirection.sendGoaway {c : Config} {state : Connection} (valid : PushDirection c state)
    (bound : Nat) : PushDirection c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : PushDirection c (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    PushDirection.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem PushDirection.stopReading {c : Config} {state next : Connection} (valid : PushDirection c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) : PushDirection c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PushDirection.abandon
      exact valid.putStream _ _ (valid id row found)

theorem PushDirection.openUnknown {c : Config} {state : Connection} (valid : PushDirection c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    PushDirection c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply valid.putStream
  simp [ClientPushRow]

theorem PushDirection.client_push_finish_refused {c : Config} {state : Connection}
    (valid : PushDirection c state) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row) (kind : row.kind = .push push)
    (expected : Bool) : Http3Engine.finishSending c state id expected = none := by
  have closed := valid id row found client (Or.inr (Or.inr ⟨push, kind⟩))
  simp [Http3Engine.finishSending, found, closed]

#print axioms PushDirection.sendHeaders
#print axioms PushDirection.sendGoaway
#print axioms PushDirection.client_push_finish_refused

end Http3Engine.Refinement

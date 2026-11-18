import Http3EngineSpec.ControlSentLifecycle
import Http3EngineSpec.ControlSentControl

namespace Http3Engine.Refinement

theorem ControlSent.sendRequest (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section)
    (absent : state.streams id = none) :
    ControlSent c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply ControlSent.emit
  apply ControlSent.afterSendSection
  have cleared : ControlSent c { state with availableBidi := none } := valid
  exact cleared.fresh absent _ (by simp [ControlRow])

theorem ControlSent.sendHeaders {c : Config} {state next : Connection} (valid : ControlSent c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    ControlSent c next := by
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
                exact ((valid.update found _ (by simp [SameControl])).afterSendSection c id sec).emit _ _
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact ((valid.update found _ (by simp [SameControl])).afterSendSection c id sec).emit _ _
      | trailers | finished | abandoned => simp [phase] at admitted

theorem ControlSent.sendData {c : Config} {state next : Connection} (valid : ControlSent c state)
    {id : Nat} {bytes : Bytes} (admitted : Http3Engine.sendData c state id bytes = some next) :
    ControlSent c next := by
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
          exact valid.update found _ (by simp [SameControl])

theorem ControlSent.finishSending {c : Config} {state next : Connection} (valid : ControlSent c state)
    {id : Nat} {expected : Bool} (admitted : Http3Engine.finishSending c state id expected = some next) :
    ControlSent c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply ControlSent.emit
      split
      · split <;> exact valid.update found _ (by simp [SameControl])
      · exact valid.update found _ (by simp [SameControl])

theorem ControlSent.openPush {c : Config} {state : Connection} (valid : ControlSent c state)
    (id push : Nat) (absent : state.streams id = none) :
    ControlSent c (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply ControlSent.emit
  have moved : ControlSent c { Http3Engine.putPush state push
      { (state.pushes push).getD {} with stream := some id } with availableUni := none } := valid
  exact moved.fresh absent _ (by simp [ControlRow])

theorem ControlSent.sendPromise (c : Config) {state : Connection} (valid : ControlSent c state)
    (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    ControlSent c (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply ControlSent.emit
  apply ControlSent.afterSendSection
  exact valid

theorem ControlSent.cancelPush (c : Config) {state : Connection} (valid : ControlSent c state)
    (push : Nat) : ControlSent c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply ControlSent.cancelStream
    exact valid

theorem ControlSent.sendGoaway (c : Config) {state : Connection} (valid : ControlSent c state)
    (bound : Nat) : ControlSent c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : ControlSent c (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    ControlSent.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem ControlSent.stopReading {c : Config} {state next : Connection} (valid : ControlSent c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) : ControlSent c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply ControlSent.emit
      apply ControlSent.abandon
      exact valid.update found _ (by simp [SameControl])

theorem ControlSent.openUnknown {c : Config} {state : Connection} (valid : ControlSent c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) (absent : state.streams id = none) :
    ControlSent c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply ControlSent.emit
  have cleared : ControlSent c { state with availableUni := none } := valid
  exact cleared.fresh absent _ (by simp [ControlRow])

#print axioms ControlSent.sendHeaders
#print axioms ControlSent.sendGoaway

end Http3Engine.Refinement

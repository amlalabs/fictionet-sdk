import Http3EngineSpec.PushDeclarationsInput

namespace Http3Engine.Refinement

theorem PushDeclarations.sendRequest {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    PushDeclarations c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PushDeclarations.emit
  apply PushDeclarations.afterSendSection
  exact valid

theorem PushDeclarations.sendHeaders {c : Config} {state next : Connection}
    (valid : PushDeclarations c state) {id : Nat} {fields : List FieldLine} {sec : Section}
    {overrideLimit : Bool} (accepted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PushDeclarations c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.sendHeaders, found] at accepted
  | some row =>
    simp only [Http3Engine.sendHeaders, found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases phase : row.sending.phase with
      | initial =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · cases parsed : (values fields ":status").head?.bind decimal with
          | none => simp [parsed] at accepted
          | some status =>
            simp only [parsed, Option.bind_some] at accepted
            split at accepted
            · cases accepted
            · split at accepted
              · cases accepted
              · cases accepted
                apply PushDeclarations.emit
                apply PushDeclarations.afterSendSection
                exact valid
      | body =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · cases accepted
            apply PushDeclarations.emit
            apply PushDeclarations.afterSendSection
            exact valid
      | trailers | finished | abandoned => simp [phase] at accepted

theorem PushDeclarations.sendData {c : Config} {state next : Connection}
    (valid : PushDeclarations c state) {id : Nat} {bytes : Bytes}
    (accepted : Http3Engine.sendData c state id bytes = some next) : PushDeclarations c next := by
  classical
  unfold Http3Engine.sendData at accepted
  split at accepted
  · cases accepted
  · cases found : state.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · cases accepted
        · cases accepted; exact valid

theorem PushDeclarations.finishSending {c : Config} {state next : Connection}
    (valid : PushDeclarations c state) {id : Nat} {expected : Bool}
    (accepted : Http3Engine.finishSending c state id expected = some next) : PushDeclarations c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at accepted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases accepted
      apply PushDeclarations.emit
      split
      · split
        · exact valid
        · rename_i previous located
          simp only [Http3Engine.putStream] at located
          apply PushDeclarations.putPushSame
          · exact valid
          all_goals simp [Http3Engine.putStream, located]
      · exact valid

theorem PushDeclarations.openPush {c : Config} {state : Connection}
    (id push : Nat) (server : c.role = .server) :
    PushDeclarations c (Http3Engine.openPush state id push) := by
  intro client
  simp [server] at client

theorem PushDeclarations.sendPromise {c : Config} {state : Connection}
    (parent push : Nat) (fields : List FieldLine) (sec : Section) (server : c.role = .server) :
    PushDeclarations c (Http3Engine.sendPromise c state parent push fields sec) := by
  intro client
  simp [server] at client

theorem PushDeclarations.increasePush {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (push : Nat) :
    PushDeclarations c (Http3Engine.increasePush state push) := valid

theorem PushDeclarations.cancelPush {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (push : Nat) :
    PushDeclarations c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  have updated := valid.putPushSame push { (state.pushes push).getD {} with cancelled := true }
    (by cases state.pushes push <;> rfl) (by cases state.pushes push <;> rfl)
    (by cases state.pushes push <;> rfl) (by simp)
  split
  · exact updated
  · apply PushDeclarations.cancelStream; exact updated

theorem PushDeclarations.sendGoaway {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (bound : Nat) :
    PushDeclarations c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : PushDeclarations c
      (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    PushDeclarations.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem PushDeclarations.stopReading {c : Config} {state next : Connection}
    (valid : PushDeclarations c state) {id : Nat}
    (accepted : Http3Engine.stopReading c state id = some next) : PushDeclarations c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at accepted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases accepted
      apply PushDeclarations.abandon
      exact valid

#print axioms PushDeclarations.finishSending
#print axioms PushDeclarations.sendGoaway

end Http3Engine.Refinement

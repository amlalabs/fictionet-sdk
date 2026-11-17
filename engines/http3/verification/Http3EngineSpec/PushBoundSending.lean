import Http3EngineSpec.PushBoundLifecycle
import Http3EngineSpec.PushBoundInput

namespace Http3Engine.Refinement

theorem PushBound.sendRequest {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    PushBound c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PushBound.emit
  apply PushBound.afterSendSection
  exact valid

theorem PushBound.headersOutput {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper)
    :
    PushBound c (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row).afterSendSection id sec

theorem PushBound.sendHeaders {c : Config} {state next : Connection} (valid : PushBound c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PushBound c next := by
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

theorem PushBound.sendData {c : Config} {state next : Connection} (valid : PushBound c state)
    {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : PushBound c next := by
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

theorem PushBound.finishSending {c : Config} {state next : Connection} (valid : PushBound c state)
    {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : PushBound c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PushBound.emit
      split
      · split
        · exact valid
        · rename_i previous foundPush
          apply PushBound.putPushSame
          · exact valid
          · simp only [Http3Engine.putStream] at foundPush
            simp [Http3Engine.putStream, foundPush]
      · exact valid

theorem PushBound.openPush {c : Config} (state : Connection)
    (id push : Nat) (server : c.role = .server) : PushBound c (Http3Engine.openPush state id push) := by
  intro client
  simp [server] at client

theorem PushBound.sendPromise {c : Config} {state : Connection} (valid : PushBound c state)
    (parent push : Nat) (fields : List FieldLine) (sec : Section) :
    PushBound c (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply PushBound.afterSendSection
  exact valid.putPushSame push _ rfl

theorem PushBound.increasePush {c : Config} {state : Connection} (valid : PushBound c state)
    (push : Nat) (monotone : ∀ old, state.sentMaximumPush = some old → old ≤ push) :
    PushBound c (Http3Engine.increasePush state push) := by
  intro client id previous found stream
  have old := valid client id previous found stream
  change id < push + 1
  cases maximum : state.sentMaximumPush with
  | none => simp [grantedPushes, maximum] at old
  | some value =>
    have below := monotone value maximum
    simp only [grantedPushes, maximum] at old
    omega

theorem PushBound.cancelPush {c : Config} {state : Connection} (valid : PushBound c state)
    (push : Nat) : PushBound c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  have updated := valid.putPushSame push
    { (state.pushes push).getD {} with cancelled := true }
    (by cases state.pushes push <;> rfl)
  split
  · exact updated
  · apply PushBound.cancelStream
    exact updated

theorem PushBound.sendGoaway {c : Config} {state : Connection} (valid : PushBound c state)
    (bound : Nat) : PushBound c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : PushBound c (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    PushBound.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem PushBound.stopReading {c : Config} {state next : Connection} (valid : PushBound c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    PushBound c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PushBound.abandon
      exact valid

theorem PushBound.encodeInstruction {c : Config} {state : Connection} (valid : PushBound c state)
    (instruction : EncoderInstr) (table : Table) :
    PushBound c (Http3Engine.encodeInstruction state instruction table) := valid

theorem PushBound.openUnknown {c : Config} {state : Connection} (valid : PushBound c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    PushBound c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  exact valid

#print axioms PushBound.sendRequest
#print axioms PushBound.sendHeaders
#print axioms PushBound.sendData
#print axioms PushBound.sendGoaway

end Http3Engine.Refinement


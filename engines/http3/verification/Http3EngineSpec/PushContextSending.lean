import Http3EngineSpec.PushContextFinish
import Http3EngineSpec.PushContextPeers

namespace Http3Engine.Refinement

theorem PushContext.serverStreams {c : Config} {state : Connection} (valid : PushContext c state)
    (server : c.role = .server) (next : Connection) (same : next.streams = state.streams) :
    PushContext c next := by
  constructor
  · intro id row found
    have old := valid.row (same ▸ found)
    refine ⟨old.1, ?_, ?_, old.2.2.2⟩
    · intro client; simp [server] at client
    · intro client; simp [server] at client
  · intro client; simp [server] at client

theorem PushContext.putServer {c : Config} {state : Connection} (valid : PushContext c state)
    (server : c.role = .server) (id : Nat) (row : Stream) (closed : row.receivingOpen = false)
    (notPrefix : row.kind ≠ .pushPrefix := by simp) :
    PushContext c (Http3Engine.putStream state id row) := by
  apply valid.putStream id row
  · refine ⟨?_, ?_, ?_, fun prefixKind => False.elim (notPrefix prefixKind)⟩
    · intro _ _ opened; simp [closed] at opened
    · intro client; simp [server] at client
    · intro client; simp [server] at client
  · intro client; simp [server] at client

theorem PushContext.sendRequest {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) (localName : id % 4 = 0) :
    PushContext c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PushContext.emit
  apply PushContext.afterSendSection
  refine PushContext.putOther valid id _ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro client
    exact valid.noAlias client (by omega)
  · simp

theorem PushContext.headersOutput {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {old : Stream} (found : state.streams id = some old)
    (row : Stream) (sec : Section) (upper : List Upper)
    (kind : row.kind = old.kind) (fields : row.requestFields = old.requestFields)
    (opened : row.receivingOpen = true → old.receivingOpen = true) :
    PushContext c (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.keep found row kind fields opened).afterSendSection id sec

theorem PushContext.sendHeaders {c : Config} {state next : Connection} (valid : PushContext c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PushContext c next := by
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
                apply PushContext.headersOutput valid found
                · rfl
                · rfl
                · exact fun open_ => open_
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            apply PushContext.headersOutput valid found
            · rfl
            · rfl
            · exact fun open_ => open_
      | trailers | finished | abandoned => simp [phase] at admitted

theorem PushContext.sendData {c : Config} {state next : Connection} (valid : PushContext c state)
    {id : Nat} {bytes : Bytes} (admitted : Http3Engine.sendData c state id bytes = some next) :
    PushContext c next := by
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
          apply PushContext.emit
          apply PushContext.keep valid found
          · rfl
          · rfl
          · exact fun open_ => open_

theorem PushContext.finishSending {c : Config} {state next : Connection} (valid : PushContext c state)
    {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : PushContext c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      have changed := valid.keep found
        { row with
          sendingOpen := false
          sender := (advanceSender c row .finish).2
          sending := { row.sending with phase := .finished, complete := true } }
        rfl rfl (fun open_ => open_)
      apply PushContext.emit
      split
      · split
        · exact changed
        · rename_i previous located
          exact changed.putPushSame _ previous _ located rfl rfl
      · exact changed

theorem PushContext.openPush {c : Config} {state : Connection} (valid : PushContext c state)
    (id push : Nat) (server : c.role = .server) : PushContext c (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply PushContext.emit
  apply PushContext.putServer
  · exact valid.serverStreams server _ rfl
  · exact server
  · rfl
  · simp

theorem PushContext.sendPromise {c : Config} {state : Connection} (valid : PushContext c state)
    (parent push : Nat) (fields : List FieldLine) (sec : Section) (server : c.role = .server) :
    PushContext c (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply PushContext.emit
  apply PushContext.afterSendSection
  exact valid.serverStreams server _ rfl

theorem PushContext.increasePush {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) : PushContext c (Http3Engine.increasePush state push) := by
  unfold Http3Engine.increasePush
  apply PushContext.emit
  exact valid

theorem PushContext.cancelPush {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) : PushContext c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  have updated := valid.putPushDefault push
    { (state.pushes push).getD {} with cancelled := true }
    (by cases state.pushes push <;> rfl) (by cases state.pushes push <;> rfl)
  split
  · exact updated
  · apply PushContext.cancelStream
    exact updated

theorem PushContext.sendGoaway {c : Config} {state : Connection} (valid : PushContext c state)
    (bound : Nat) : PushContext c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : PushContext c (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    PushContext.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem PushContext.stopReading {c : Config} {state next : Connection} (valid : PushContext c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) : PushContext c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PushContext.abandon
      apply PushContext.keep valid found
      · rfl
      · rfl
      · simp

theorem PushContext.openUnknown {c : Config} {state : Connection} (valid : PushContext c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error)
    (localName : id % 4 = if c.role = .client then 2 else 3) :
    PushContext c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply PushContext.emit
  refine PushContext.putOther valid id _ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro client
    apply valid.noAlias client
    simp only [client, ite_true] at localName
    omega
  · simp

#print axioms PushContext.sendRequest
#print axioms PushContext.sendHeaders
#print axioms PushContext.finishSending
#print axioms PushContext.openPush

end Http3Engine.Refinement

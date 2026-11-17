import Http3EngineSpec.ReceiveWindowPeers

namespace Http3Engine.Refinement

theorem ReceiveWindow.serverPushes {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (server : c.role = .server) (next : Connection)
    (streams : next.streams = state.streams) (goaway : next.sentGoaway = state.sentGoaway) :
    ReceiveWindow c next := by
  intro id row found opened
  have facts := valid id row (streams ▸ found) opened
  refine ⟨?_, ?_⟩
  · simpa only [goaway] using facts.1
  · intro client
    simp [server] at client

theorem ReceiveWindow.sendRequest {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) (target : Target) (fields : List FieldLine)
    (sec : Section) (client : c.role = .client) :
    ReceiveWindow c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply ReceiveWindow.emit
  apply ReceiveWindow.afterSendSection
  apply valid.putStream
  intro _
  constructor
  · intro server
    simp [client] at server
  · intro _ push kind
    cases kind

theorem ReceiveWindow.sendHeaders {c : Config} {state next : Connection}
    (valid : ReceiveWindow c state) {id : Nat} {fields : List FieldLine} {sec : Section}
    {overrideLimit : Bool} (accepted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    ReceiveWindow c next := by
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
                apply ReceiveWindow.emit
                apply ReceiveWindow.afterSendSection
                apply ReceiveWindow.keep valid found
                · rfl
                · exact fun opened => opened
      | body =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · cases accepted
            apply ReceiveWindow.emit
            apply ReceiveWindow.afterSendSection
            apply ReceiveWindow.keep valid found
            · rfl
            · exact fun opened => opened
      | trailers | finished | abandoned => simp [phase] at accepted

theorem ReceiveWindow.sendData {c : Config} {state next : Connection}
    (valid : ReceiveWindow c state) {id : Nat} {bytes : Bytes}
    (accepted : Http3Engine.sendData c state id bytes = some next) : ReceiveWindow c next := by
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
        · cases accepted
          apply ReceiveWindow.emit
          apply ReceiveWindow.keep valid found
          · rfl
          · exact fun opened => opened

theorem ReceiveWindow.finishSending {c : Config} {state next : Connection}
    (valid : ReceiveWindow c state) {id : Nat} {expected : Bool}
    (accepted : Http3Engine.finishSending c state id expected = some next) : ReceiveWindow c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at accepted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases accepted
      have changed := valid.keep found
        { row with
          sendingOpen := false
          sender := (advanceSender c row .finish).2
          sending := { row.sending with phase := .finished, complete := true } }
        rfl (fun opened => opened)
      apply ReceiveWindow.emit
      split
      · split
        · exact changed
        · rename_i previous located
          exact changed.updatePush located _ (fun active => active)
      · exact changed

theorem ReceiveWindow.openPush {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id push : Nat) (server : c.role = .server) :
    ReceiveWindow c (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  apply ReceiveWindow.emit
  apply ReceiveWindow.putStream
  · exact valid.serverPushes server _ rfl rfl
  · exact WindowRow.closed c _ _ id _ rfl

theorem ReceiveWindow.sendPromise {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (parent push : Nat) (fields : List FieldLine) (sec : Section)
    (server : c.role = .server) : ReceiveWindow c (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply ReceiveWindow.emit
  apply ReceiveWindow.afterSendSection
  exact valid.serverPushes server _ rfl rfl

theorem ReceiveWindow.cancelPush {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (push : Nat) :
    ReceiveWindow c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  have updatedContext := context.putPushDefault push
    { (state.pushes push).getD {} with cancelled := true }
    (by cases state.pushes push <;> rfl) (by cases state.pushes push <;> rfl)
  split
  · rename_i unlinked
    apply valid.putPushUnlinked context
    cases present : state.pushes push with
    | none => simp
    | some previous => simpa [present] using unlinked
  · rename_i id linked
    have outside : WindowOutside c
        (Http3Engine.putPush state push { (state.pushes push).getD {} with cancelled := true }) id := by
      cases present : state.pushes push with
      | none => simp [present] at linked
      | some previous =>
        exact valid.putPushOutside context push _ present (by simpa [present] using linked)
    apply WindowOutside.cancelStream
    · exact outside
    · exact updatedContext

theorem ReceiveWindow.stopReading {c : Config} {state next : Connection}
    (valid : ReceiveWindow c state) {id : Nat}
    (accepted : Http3Engine.stopReading c state id = some next) : ReceiveWindow c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at accepted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases accepted
      apply ReceiveWindow.abandon
      apply ReceiveWindow.keep valid found
      · rfl
      · simp

theorem ReceiveWindow.openUnknown {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    ReceiveWindow c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply ReceiveWindow.emit
  apply valid.putStream
  exact WindowRow.other c _ _ id _ (by simp) (by simp)

#print axioms ReceiveWindow.sendRequest
#print axioms ReceiveWindow.finishSending
#print axioms ReceiveWindow.cancelPush

end Http3Engine.Refinement

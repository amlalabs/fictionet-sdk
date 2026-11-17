import Http3EngineSpec.CompletedClosedPeers

namespace Http3Engine.Refinement

theorem CompletedClosed.sendRequest {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (context : PushContext c state) (id : Nat) (target : Target) (fields : List FieldLine)
    (sec : Section) (localName : id % 4 = 0) :
    CompletedClosed c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply CompletedClosed.emit
  apply CompletedClosed.afterSendSection
  exact valid.putOther id _ (fun client => context.noAlias client (by omega))

theorem CompletedClosed.headersOutput {c : Config} {state : Connection} (valid : CompletedClosed c state)
    {id : Nat} {old : Stream} (found : state.streams id = some old)
    (row : Stream) (sec : Section) (upper : List Upper)
    (opened : row.receivingOpen = true → old.receivingOpen = true) :
    CompletedClosed c (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.keep found row opened).afterSendSection id sec

theorem CompletedClosed.sendHeaders {c : Config} {state next : Connection} (valid : CompletedClosed c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    CompletedClosed c next := by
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
                exact valid.headersOutput found _ _ _ (fun opened => opened)
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact valid.headersOutput found _ _ _ (fun opened => opened)
      | trailers | finished | abandoned => simp [phase] at admitted

theorem CompletedClosed.sendData {c : Config} {state next : Connection} (valid : CompletedClosed c state)
    {id : Nat} {bytes : Bytes} (admitted : Http3Engine.sendData c state id bytes = some next) :
    CompletedClosed c next := by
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
          apply CompletedClosed.emit
          exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.finishSending {c : Config} {state next : Connection} (valid : CompletedClosed c state)
    (client : c.role = .client) (direction : PushDirection c state) {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : CompletedClosed c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    cases kind : row.kind
    case push push =>
      have refused := direction.client_push_finish_refused client found kind expected
      rw [refused] at admitted
      cases admitted
    all_goals
      simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
      split at admitted
      · cases admitted
      · cases admitted
        simp only [kind]
        apply CompletedClosed.emit
        exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.increasePush {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (push : Nat) : CompletedClosed c (Http3Engine.increasePush state push) := by
  unfold Http3Engine.increasePush
  exact valid

theorem CompletedClosed.cancelPush {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (push : Nat) : CompletedClosed c (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  have updated := valid.putDefault push { (state.pushes push).getD {} with cancelled := true }
    (by cases state.pushes push <;> simp) (by cases state.pushes push <;> rfl)
  split
  · exact updated
  · apply CompletedClosed.cancelStream
    exact updated

theorem CompletedClosed.stopReading {c : Config} {state next : Connection} (valid : CompletedClosed c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) : CompletedClosed c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      exact (valid.putStreamClosed id _ rfl).abandon id

theorem CompletedClosed.openUnknown {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    CompletedClosed c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  apply CompletedClosed.emit
  exact valid.putStreamClosed id _ rfl

#print axioms CompletedClosed.sendRequest
#print axioms CompletedClosed.sendHeaders
#print axioms CompletedClosed.finishSending

end Http3Engine.Refinement

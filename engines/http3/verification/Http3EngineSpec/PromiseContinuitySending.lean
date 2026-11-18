import Http3EngineSpec.PromiseContinuityControl
import Http3EngineSpec.PromiseContinuityLifecycle

namespace Http3Engine.Refinement

theorem PromiseContinuity.sendRequest (c : Config) (state : Connection) (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) :
    PromiseContinuity state (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PromiseContinuity.trans ?_ (PromiseContinuity.emit _ _ _)
  apply PromiseContinuity.trans ?_ (PromiseContinuity.afterSendSection c _ id sec)
  exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.headersOutput (c : Config) (state : Connection)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper) :
    PromiseContinuity state (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  ((PromiseContinuity.putStream state id row).trans (PromiseContinuity.afterSendSection c _ id sec)).trans
    (PromiseContinuity.emit _ _ _)

theorem PromiseContinuity.sendHeaders (c : Config) {state next : Connection}
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PromiseContinuity state next := by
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
                exact .headersOutput c state _ _ _ _
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact .headersOutput c state _ _ _ _
      | trailers | finished | abandoned => simp [phase] at admitted

theorem PromiseContinuity.sendData (c : Config) {state next : Connection} {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : PromiseContinuity state next := by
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
          exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.finishSending (c : Config) {state next : Connection} (client : c.role = .client)
    (direction : PushDirection c state) {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : PromiseContinuity state next := by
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
        exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.increasePush (state : Connection) (maximum : Nat)
    (monotone : ∀ old, state.sentMaximumPush = some old → old ≤ maximum) :
    PromiseContinuity state (Http3Engine.increasePush state maximum) := by
  have grants : grantedPushes state ≤ maximum + 1 := by
    cases old : state.sentMaximumPush with
    | none => simp [grantedPushes, old]
    | some value => have := monotone value old; simp [grantedPushes, old]; omega
  refine ⟨le_refl _, ?_, ?_, fun valid => valid.increasePush maximum, .keep rfl⟩
  · intro _ push discarded
    change push < maximum + 1 ∧ push ∉ state.pushPermissions ++
      List.range' (grantedPushes state) (maximum + 1 - grantedPushes state)
    refine ⟨by have := discarded.1; omega, ?_⟩
    rw [List.mem_append, not_or]
    refine ⟨discarded.2, ?_⟩
    intro present
    obtain ⟨index, _, equal⟩ := List.mem_range'.mp present
    have := discarded.1
    omega
  · intro _ push previous found _ _
    exact Or.inr ⟨previous, found, rfl, rfl⟩

theorem PromiseContinuity.cancelPush (c : Config) (state : Connection) (push : Nat) :
    PromiseContinuity state (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  have updated := PromiseContinuity.putPush state push
    { (state.pushes push).getD {} with cancelled := true }
    (by cases state.pushes push <;> rfl) (by cases state.pushes push <;> rfl)
    (by cases state.pushes push <;> simp)
  split
  · exact updated.trans (PromiseContinuity.emit _ _ _)
  · apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ _ _)
    exact updated.trans (PromiseContinuity.emit _ _ _)

theorem PromiseContinuity.stopReading (c : Config) {state next : Connection} {id : Nat}
    (admitted : Http3Engine.stopReading c state id = some next) : PromiseContinuity state next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      exact ((PromiseContinuity.putStream state id _).trans (PromiseContinuity.abandon c _ id)).trans
        (PromiseContinuity.emit _ _ _)

theorem PromiseContinuity.openUnknown (state : Connection) (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    PromiseContinuity state (Http3Engine.openUnknown state id kind bytes error) := .keep rfl rfl rfl rfl

#print axioms PromiseContinuity.finishSending
#print axioms PromiseContinuity.sendHeaders
#print axioms PromiseContinuity.increasePush

end Http3Engine.Refinement

import Http3EngineSpec.PushCompletionPeers

namespace Http3Engine.Refinement

theorem DeliveredBy.sendRequest {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) :
    DeliveredBy known (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply DeliveredBy.emit
  apply DeliveredBy.afterSendSection
  exact valid

theorem DeliveredBy.headersOutput {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper) :
    DeliveredBy known (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row).afterSendSection c id sec

theorem DeliveredBy.sendHeaders {known : Nat → Nat → Prop} {state next : Connection}
    (valid : DeliveredBy known state) (c : Config)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    DeliveredBy known next := by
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
                exact valid.headersOutput c _ _ _ _
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact valid.headersOutput c _ _ _ _
      | trailers | finished | abandoned => simp [phase] at admitted

theorem DeliveredBy.sendData {known : Nat → Nat → Prop} {state next : Connection}
    (valid : DeliveredBy known state) (c : Config) {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : DeliveredBy known next := by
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

theorem DeliveredBy.finishSending {known : Nat → Nat → Prop} {state next : Connection}
    (valid : DeliveredBy known state) (c : Config) (client : c.role = .client)
    (direction : PushDirection c state) {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : DeliveredBy known next := by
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
        exact valid

theorem DeliveredBy.openPush {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (id push : Nat) :
    DeliveredBy known (Http3Engine.openPush state id push) := by
  unfold Http3Engine.openPush
  exact valid.putDefault push _ (by cases state.pushes push <;> rfl)

theorem DeliveredBy.sendPromise {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (parent push : Nat)
    (fields : List FieldLine) (sec : Section) :
    DeliveredBy known (Http3Engine.sendPromise c state parent push fields sec) := by
  unfold Http3Engine.sendPromise
  apply DeliveredBy.afterSendSection
  exact valid.putDefault push _ rfl

theorem DeliveredBy.increasePush {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (push : Nat)
    (monotone : ∀ old, state.sentMaximumPush = some old → old ≤ push) :
    DeliveredBy known (Http3Engine.increasePush state push) := by
  have grants : grantedPushes state ≤ push + 1 := by
    cases old : state.sentMaximumPush with
    | none => simp [grantedPushes, old]
    | some value => have := monotone value old; simp [grantedPushes, old]; omega
  constructor
  · exact valid.delivered
  · intro id discarded
    apply valid.discarded id
    have range : id ∈ List.range' (grantedPushes state) (push + 1 - grantedPushes state) ↔
        grantedPushes state ≤ id ∧ id < push + 1 := by
      rw [List.mem_range']
      constructor
      · rintro ⟨index, below, same⟩
        omega
      · rintro ⟨lower, upper⟩
        exact ⟨id - grantedPushes state, by omega, by omega⟩
    change id < push + 1 ∧ id ∉ state.pushPermissions ++
      List.range' (grantedPushes state) (push + 1 - grantedPushes state) at discarded
    simp only [List.mem_append, range, not_or] at discarded
    exact ⟨by omega, discarded.2.1⟩

theorem DeliveredBy.cancelPush {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (push : Nat) :
    DeliveredBy known (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  have updated := valid.putDefault push
    { (state.pushes push).getD {} with cancelled := true }
    (by cases state.pushes push <;> rfl)
  split
  · exact updated
  · apply DeliveredBy.cancelStream
    exact updated

theorem DeliveredBy.sendGoaway {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (bound : Nat) :
    DeliveredBy known (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : DeliveredBy known
      (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    DeliveredBy.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem DeliveredBy.stopReading {known : Nat → Nat → Prop} {state next : Connection}
    (valid : DeliveredBy known state) (c : Config) {id : Nat}
    (admitted : Http3Engine.stopReading c state id = some next) : DeliveredBy known next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply DeliveredBy.abandon
      exact valid

theorem DeliveredBy.openUnknown {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    DeliveredBy known (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  exact valid

#print axioms DeliveredBy.finishSending
#print axioms DeliveredBy.sendHeaders
#print axioms DeliveredBy.sendGoaway

end Http3Engine.Refinement

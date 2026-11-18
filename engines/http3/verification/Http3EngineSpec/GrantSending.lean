import Http3EngineSpec.GrantLifecycle
import Http3EngineSpec.GrantControl

namespace Http3Engine.Refinement

@[simp] theorem grants_send_request (c : Config) (state : Connection) (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) :
    grantView (Http3Engine.sendRequest c state id target fields sec) = grantView state := by
  unfold Http3Engine.sendRequest
  rw [grants_emit, grants_after_send_section]
  rfl

@[simp] theorem grants_send_promise (c : Config) (state : Connection) (parent push : Nat)
    (fields : List FieldLine) (sec : Section) :
    grantView (Http3Engine.sendPromise c state parent push fields sec) = grantView state := by
  unfold Http3Engine.sendPromise
  rw [grants_emit, grants_after_send_section]
  rfl

theorem grants_send_headers (c : Config) {state next : Connection}
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    grantView next = grantView state := by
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
                rw [grants_emit, grants_after_send_section, grants_put_stream]
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            rw [grants_emit, grants_after_send_section, grants_put_stream]
      | trailers | finished | abandoned => simp [phase] at admitted

theorem grants_send_data (c : Config) {state next : Connection} {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : grantView next = grantView state := by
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
        · cases admitted; rfl

theorem grants_finish_sending (c : Config) {state next : Connection} {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : grantView next = grantView state := by
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      repeat' first | rfl | split

@[simp] theorem grants_cancel_push (c : Config) (state : Connection) (push : Nat) :
    grantView (Http3Engine.cancelPush c state push) = grantView state := by
  unfold Http3Engine.cancelPush
  repeat' first | rfl | simp only [grants_cancel_stream] | split

theorem grants_stop_reading (c : Config) {state next : Connection} {id : Nat}
    (admitted : Http3Engine.stopReading c state id = some next) : grantView next = grantView state := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      rw [grants_emit, grants_abandon, grants_put_stream]

theorem discarded_increase_push (state : Connection) (maximum push : Nat)
    (monotone : ∀ old, state.sentMaximumPush = some old → old ≤ maximum) :
    DiscardedPush (Http3Engine.increasePush state maximum) push ↔ DiscardedPush state push := by
  have grants : grantedPushes state ≤ maximum + 1 := by
    cases old : state.sentMaximumPush with
    | none => simp [grantedPushes, old]
    | some value => have := monotone value old; simp [grantedPushes, old]; omega
  have range : push ∈ List.range' (grantedPushes state) (maximum + 1 - grantedPushes state) ↔
      grantedPushes state ≤ push ∧ push < maximum + 1 := by
    rw [List.mem_range']
    constructor
    · rintro ⟨index, below, same⟩; omega
    · rintro ⟨lower, upper⟩
      exact ⟨push - grantedPushes state, by omega, by omega⟩
  change (push < maximum + 1 ∧ push ∉ state.pushPermissions ++
    List.range' (grantedPushes state) (maximum + 1 - grantedPushes state)) ↔
    (push < grantedPushes state ∧ push ∉ state.pushPermissions)
  simp only [List.mem_append, range, not_or]
  constructor
  · rintro ⟨upper, absent, outside⟩
    exact ⟨by omega, absent⟩
  · rintro ⟨below, absent⟩
    exact ⟨by omega, absent, by omega⟩

#print axioms grants_send_headers
#print axioms grants_finish_sending
#print axioms discarded_increase_push

end Http3Engine.Refinement

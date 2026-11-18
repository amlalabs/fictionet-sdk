import Http3EngineSpec.PromiseGrantLifecycle
import Http3EngineSpec.PromiseGrantInput

namespace Http3Engine.Refinement

theorem PromiseGrant.sendRequest {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (target : Target) (fields : List FieldLine) (sec : Section) :
    PromiseGrant c (Http3Engine.sendRequest c state id target fields sec) := by
  unfold Http3Engine.sendRequest
  apply PromiseGrant.emit
  apply PromiseGrant.afterSendSection
  exact valid

theorem PromiseGrant.headersOutput {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (sec : Section) (row : Stream) (upper : List Upper) :
    PromiseGrant c (Http3Engine.emit
      (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) :=
  (valid.putStream id row).afterSendSection id sec

theorem PromiseGrant.sendHeaders {c : Config} {state next : Connection} (valid : PromiseGrant c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c state id fields sec overrideLimit = some next) :
    PromiseGrant c next := by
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

theorem PromiseGrant.sendData {c : Config} {state next : Connection} (valid : PromiseGrant c state)
    {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c state id bytes = some next) : PromiseGrant c next := by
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

theorem PromiseGrant.finishSending {c : Config} {state next : Connection} (valid : PromiseGrant c state)
    {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c state id expected = some next) : PromiseGrant c next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PromiseGrant.emit
      split
      · split
        · exact valid
        · rename_i previous foundPush
          exact (valid.putStream _ _).putPushSame _ _ previous foundPush rfl rfl (Or.inr rfl)
      · exact valid

/-- A server opens a push stream only for a retained promise, which the
grant already bounds by the peer's MAX_PUSH_ID. -/
theorem PromiseGrant.openPush {c : Config} {state : Connection} (valid : PromiseGrant c state)
    {id push : Nat} (admitted : CanOpenPush c state id push) :
    PromiseGrant c (Http3Engine.openPush state id push) := by
  obtain ⟨server, _, _, _, _, p, found, named, _, _⟩ := admitted
  unfold Http3Engine.openPush
  apply PromiseGrant.emit
  apply PromiseGrant.putStream
  apply valid.putPush push { (state.pushes push).getD {} with stream := some id }
  · intro _
    rw [found]
    exact ⟨named, ((valid push p found).1 server).2⟩
  · intro client
    simp [server] at client

/-- A server's promise names an identity admitted under the peer's
MAX_PUSH_ID (`CanPromise`) and records its fields. -/
theorem PromiseGrant.sendPromise {c : Config} {state : Connection} (valid : PromiseGrant c state)
    {parent push : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : CanPromise c state parent push fields sec overrideLimit) :
    PromiseGrant c (Http3Engine.sendPromise c state parent push fields sec) := by
  obtain ⟨server, _, _, _, _, _, granted, _⟩ := admitted
  unfold Http3Engine.sendPromise
  apply PromiseGrant.afterSendSection
  apply valid.putPush push
  · intro _
    exact ⟨Option.some_ne_none fields, granted⟩
  · intro client
    simp [server] at client

/-- MAX_PUSH_ID sent by a client never decreases (`CanIncreasePush`). -/
theorem PromiseGrant.increasePush {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Nat) (monotone : ∀ old, state.sentMaximumPush = some old → old ≤ push) :
    PromiseGrant c (Http3Engine.increasePush state push) := by
  intro other p found
  obtain ⟨server, client⟩ := valid other p found
  refine ⟨server, fun role => ⟨(client role).1, fun named => ?_⟩⟩
  obtain ⟨n, maximum, below⟩ := (client role).2 named
  exact ⟨push, rfl, Nat.le_trans below (monotone n maximum)⟩

theorem PromiseGrant.cancelPush {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Nat) (admitted : CanCancelPush c state push) :
    PromiseGrant c (Http3Engine.cancelPush c state push) := by
  obtain ⟨_, p, found, _⟩ := admitted
  unfold Http3Engine.cancelPush
  dsimp only
  have updated := valid.cancelEntry push {} rfl (fun _ => by simp [found])
  split
  · exact updated
  · apply PromiseGrant.cancelStream
    exact updated

theorem PromiseGrant.sendGoaway {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (bound : Nat) : PromiseGrant c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : PromiseGrant c
      (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    PromiseGrant.emitControl (state := { state with sentGoaway := some bound }) valid _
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

theorem PromiseGrant.stopReading {c : Config} {state next : Connection} (valid : PromiseGrant c state)
    {id : Nat} (admitted : Http3Engine.stopReading c state id = some next) :
    PromiseGrant c next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply PromiseGrant.abandon
      exact valid

theorem PromiseGrant.encodeInstruction {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (instruction : EncoderInstr) (table : Table) :
    PromiseGrant c (Http3Engine.encodeInstruction state instruction table) := valid

theorem PromiseGrant.openUnknown {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id kind : Nat) (bytes : Bytes) (error : Option Error) :
    PromiseGrant c (Http3Engine.openUnknown state id kind bytes error) := by
  unfold Http3Engine.openUnknown
  exact valid

#print axioms PromiseGrant.sendHeaders
#print axioms PromiseGrant.finishSending
#print axioms PromiseGrant.openPush
#print axioms PromiseGrant.sendPromise
#print axioms PromiseGrant.increasePush
#print axioms PromiseGrant.cancelPush
#print axioms PromiseGrant.sendGoaway

end Http3Engine.Refinement

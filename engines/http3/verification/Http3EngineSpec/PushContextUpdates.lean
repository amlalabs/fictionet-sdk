import Http3EngineSpec.PushContext

namespace Http3Engine.Refinement

theorem PushContext.unlinkedRow {c : Config} {state : Connection} (valid : PushContext c state)
    (client : c.role = .client) {id : Nat} {row : Stream}
    (found : state.streams id = some row) (other : ∀ push, row.kind ≠ .push push) :
    ProviderNoRetainedAlias state id := by
  intro push promise located stream
  exact other push ((valid.reference client located stream).2 row found)

theorem PushContext.replaceDetached {c : Config} {state : Connection} (valid : PushContext c state)
    {push : Nat} {old : Push} (found : state.pushes push = some old) (promise : Push)
    (stream : promise.stream = old.stream)
    (detached : ∀ id, old.stream = some id → state.streams id = none) :
    PushContext c (Http3Engine.putPush state push promise) := by
  constructor
  · intro id row located
    have rowValid := valid.row located
    refine ⟨rowValid.1, ?_, rowValid.2.2⟩
    intro client other kind
    obtain ⟨p, pFound, pStream, fields⟩ := rowValid.2.1 client other kind
    by_cases equal : other = push
    · subst other
      rw [found] at pFound
      cases pFound
      change state.streams id = some row at located
      rw [detached id pStream] at located
      cases located
    · exact ⟨p, by simpa [Http3Engine.putPush, equal] using pFound, pStream, fields⟩
  · intro client other p located id pStream
    by_cases equal : other = push
    · subst other
      simp only [Http3Engine.putPush, ↓reduceIte, Option.some.injEq] at located
      subst p
      have oldStream := stream.symm.trans pStream
      refine ⟨(valid.reference client found oldStream).1, ?_⟩
      intro row rowFound
      change state.streams id = some row at rowFound
      rw [detached id oldStream] at rowFound
      cases rowFound
    · exact valid.reference client (by simpa [Http3Engine.putPush, equal] using located) pStream

theorem PushContext.attachDeclaration {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) (promise : Push)
    (stream : promise.stream = ((state.pushes push).getD { firstSeen := state.now }).stream) :
    PushContext c (match promise.stream with
      | none => Http3Engine.putPush state push promise
      | some id => match state.streams id with
        | none => Http3Engine.putPush state push promise
        | some row => Http3Engine.putStream (Http3Engine.putPush state push promise) id
            { row with requestFields := preparedPromise promise }) := by
  cases oldFound : state.pushes push with
  | none =>
    have empty : promise.stream = none := by simpa [oldFound] using stream
    simp only [empty]
    apply valid.putPushAbsent push promise empty
    intro old found
    simp [oldFound] at found
  | some old =>
    have same : promise.stream = old.stream := by simpa [oldFound] using stream
    cases linked : promise.stream with
    | none =>
      apply valid.putPushAbsent push promise linked
      intro previous found
      rw [oldFound] at found
      cases found
      exact same.symm.trans linked
    | some id =>
      dsimp only
      have oldLink := same.symm.trans linked
      cases rowFound : state.streams id with
      | none =>
        apply valid.replaceDetached oldFound promise same
        intro other otherLink
        have equal : other = id := by simpa using otherLink.symm.trans oldLink
        simpa [equal] using rowFound
      | some row =>
        exact valid.updateLinked oldFound oldLink rowFound promise
          { row with requestFields := preparedPromise promise } linked rfl rfl (fun open_ => open_)

theorem PushContext.abandon {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) : PushContext c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.keep found { row with decodingAbandoned := true } rfl rfl (fun open_ => open_)

theorem PushContext.cancelStream {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (error : Error) (processed : Bool := false) :
    PushContext c (Http3Engine.cancelStream c state id error processed) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    have changed := (valid.keep found
      { row with
        receivingOpen := false
        sendingOpen := false
        pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      rfl rfl (by simp)).abandon id
    dsimp only
    apply PushContext.emit
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split
    · exact changed
    · rename_i previous located
      exact changed.putPushSame _ previous _ located rfl rfl

theorem PushContext.faultResult {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    PushContext c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem PushContext.emitControl {c : Config} {state : Connection} (valid : PushContext c state)
    (frame : Frame) : PushContext c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem PushContext.fold {c : Config} {state : Connection} (valid : PushContext c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, PushContext c next → PushContext c (step next id)) :
    PushContext c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

#print axioms PushContext.attachDeclaration
#print axioms PushContext.cancelStream
#print axioms PushContext.fold

end Http3Engine.Refinement

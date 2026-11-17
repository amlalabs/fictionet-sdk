import Http3EngineSpec.PushPreparation

namespace Http3Engine.Refinement

noncomputable def preparedPromise (promise : Push) : List FieldLine :=
  if promise.repaired then repairFields (normalize (promise.fields.getD []))
  else normalize (promise.fields.getD [])

/-- A push row uses exactly the preparation recorded with its raw promise.
Only a client can have an open receiving direction on a push stream. -/
def PushRow (c : Config) (pushes : Nat → Option Push) (id : Nat) (row : Stream) : Prop :=
  (∀ push, row.kind = .push push → row.receivingOpen = true → c.role = .client) ∧
  (c.role = .client → ∀ push, row.kind = .push push →
    ∃ promise, pushes push = some promise ∧ promise.stream = some id ∧
      row.requestFields = preparedPromise promise) ∧
  (c.role = .client → row.kind = .prefix ∨ row.kind = .pushPrefix → id % 4 = 3) ∧
  (row.kind = .pushPrefix → c.role = .client)

/-- Backlinks also cover closed rows, because cancellation and repeated
promises can still consult them before retirement. Retired stream names stay
peer unidirectional names while their push metadata is retained. -/
def PushContext (c : Config) (state : Connection) : Prop :=
  (∀ id row, state.streams id = some row → PushRow c state.pushes id row) ∧
  (c.role = .client → ∀ push promise, state.pushes push = some promise →
    ∀ id, promise.stream = some id → id % 4 = 3 ∧
      ∀ row, state.streams id = some row → row.kind = .push push)

theorem initial_push_context (c : Config) (negotiated : Negotiated) :
    PushContext c (initial c negotiated) := by simp [PushContext, initial]

theorem PushContext.row {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) :
    PushRow c state.pushes id row := valid.1 id row found

theorem PushContext.reference {c : Config} {state : Connection} (valid : PushContext c state)
    (client : c.role = .client) {push : Nat} {promise : Push}
    (found : state.pushes push = some promise) {id : Nat} (stream : promise.stream = some id) :
    id % 4 = 3 ∧ ∀ row, state.streams id = some row → row.kind = .push push :=
  valid.2 client push promise found id stream

theorem PushRow.nonPush (c : Config) (pushes : Nat → Option Push) (id : Nat) (row : Stream)
    (other : ∀ push, row.kind ≠ .push push)
    (peerName : c.role = .client → row.kind = .prefix ∨ row.kind = .pushPrefix → id % 4 = 3)
    (prefixRole : row.kind = .pushPrefix → c.role = .client) :
    PushRow c pushes id row := by
  refine ⟨?_, ?_, peerName, prefixRole⟩
  · intro push kind; exact False.elim (other push kind)
  · intro _ push kind; exact False.elim (other push kind)

theorem PushRow.keep {c : Config} {pushes : Nat → Option Push} {id : Nat} {old row : Stream}
    (valid : PushRow c pushes id old) (kind : row.kind = old.kind)
    (fields : row.requestFields = old.requestFields)
    (opened : row.receivingOpen = true → old.receivingOpen = true) : PushRow c pushes id row := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro push pushed open_
    exact valid.1 push (kind ▸ pushed) (opened open_)
  · intro client push pushed
    obtain ⟨promise, found, stream, prepared⟩ := valid.2.1 client push (kind ▸ pushed)
    exact ⟨promise, found, stream, fields.trans prepared⟩
  · intro client prefixKind
    exact valid.2.2.1 client (kind ▸ prefixKind)
  · intro prefixKind
    exact valid.2.2.2 (kind ▸ prefixKind)

theorem PushContext.putStream {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (row : Stream) (rowValid : PushRow c state.pushes id row)
    (back : c.role = .client → ∀ push promise, state.pushes push = some promise →
      promise.stream = some id → row.kind = .push push) :
    PushContext c (Http3Engine.putStream state id row) := by
  constructor
  · intro sid existing found
    simp only [Http3Engine.putStream] at found
    split at found
    · rename_i same
      subst sid
      cases found
      exact rowValid
    · exact valid.row found
  · intro client push promise found sid stream
    have reference := valid.reference client found stream
    refine ⟨reference.1, ?_⟩
    intro existing located
    simp only [Http3Engine.putStream] at located
    split at located
    · rename_i same
      subst sid
      cases located
      exact back client push promise found stream
    · exact reference.2 existing located

theorem PushContext.keep {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {old : Stream} (found : state.streams id = some old) (row : Stream)
    (kind : row.kind = old.kind) (fields : row.requestFields = old.requestFields)
    (opened : row.receivingOpen = true → old.receivingOpen = true) :
    PushContext c (Http3Engine.putStream state id row) := by
  apply valid.putStream id row ((valid.row found).keep kind fields opened)
  intro client push promise located stream
  exact kind.trans ((valid.reference client located stream).2 old found)

theorem PushContext.noAlias {c : Config} {state : Connection} (valid : PushContext c state)
    (client : c.role = .client) {id : Nat} (localName : id % 4 ≠ 3) :
    ProviderNoRetainedAlias state id := by
  intro push promise found stream
  exact localName (valid.reference client found stream).1

theorem PushContext.putOther {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (row : Stream) (other : ∀ push, row.kind ≠ .push push)
    (peerName : c.role = .client → row.kind = .prefix ∨ row.kind = .pushPrefix → id % 4 = 3)
    (unused : c.role = .client → ProviderNoRetainedAlias state id)
    (prefixRole : row.kind = .pushPrefix → c.role = .client := by simp_all) :
    PushContext c (Http3Engine.putStream state id row) := by
  apply valid.putStream id row (PushRow.nonPush c state.pushes id row other peerName prefixRole)
  intro client push promise found stream
  exact False.elim (unused client push promise found stream)

theorem PushContext.emit {c : Config} {state : Connection} (valid : PushContext c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    PushContext c (Http3Engine.emit state lower upper) := valid

theorem PushContext.putPushSame {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) (old promise : Push) (found : state.pushes push = some old)
    (stream : promise.stream = old.stream) (prepared : preparedPromise promise = preparedPromise old) :
    PushContext c (Http3Engine.putPush state push promise) := by
  constructor
  · intro id row located
    have rowValid := valid.row located
    refine ⟨rowValid.1, ?_, rowValid.2.2⟩
    intro client other kind
    obtain ⟨previous, previousFound, linked, fields⟩ := rowValid.2.1 client other kind
    by_cases equal : other = push
    · subst other
      rw [found] at previousFound
      cases previousFound
      exact ⟨promise, by simp [Http3Engine.putPush], stream.trans linked, fields.trans prepared.symm⟩
    · exact ⟨previous, by simpa [Http3Engine.putPush, equal] using previousFound, linked, fields⟩
  · intro client other previous located id linked
    by_cases equal : other = push
    · subst other
      simp only [Http3Engine.putPush, ↓reduceIte, Option.some.injEq] at located
      subst previous
      exact valid.reference client found (stream.symm.trans linked)
    · exact valid.reference client (by simpa [Http3Engine.putPush, equal] using located) linked

theorem PushContext.putPushAbsent {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) (promise : Push) (unlinked : promise.stream = none)
    (unused : ∀ old, state.pushes push = some old → old.stream = none) :
    PushContext c (Http3Engine.putPush state push promise) := by
  constructor
  · intro id row located
    have rowValid := valid.row located
    refine ⟨rowValid.1, ?_, rowValid.2.2⟩
    intro client other kind
    obtain ⟨previous, found, stream, fields⟩ := rowValid.2.1 client other kind
    by_cases equal : other = push
    · subst other
      rw [unused previous found] at stream
      cases stream
    · exact ⟨previous, by simpa [Http3Engine.putPush, equal] using found, stream, fields⟩
  · intro client other previous located id linked
    by_cases equal : other = push
    · subst other
      simp only [Http3Engine.putPush, ↓reduceIte, Option.some.injEq] at located
      subst previous
      rw [unlinked] at linked
      cases linked
    · exact valid.reference client (by simpa [Http3Engine.putPush, equal] using located) linked

theorem PushContext.putPushDefault {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) (promise : Push)
    (stream : promise.stream = ((state.pushes push).getD { firstSeen := state.now }).stream)
    (prepared : preparedPromise promise = preparedPromise ((state.pushes push).getD { firstSeen := state.now })) :
    PushContext c (Http3Engine.putPush state push promise) := by
  cases found : state.pushes push with
  | none =>
    apply valid.putPushAbsent push promise (by simpa [found] using stream)
    intro old located
    simp [found] at located
  | some old =>
    exact valid.putPushSame push old promise found (by simpa [found] using stream)
      (by simpa [found] using prepared)

/-- A repeated promise replaces its raw preparation and the linked row
together. Backlinks rule out changing another pushed response's context. -/
theorem PushContext.updateLinked {c : Config} {state : Connection} (valid : PushContext c state)
    {push id : Nat} {old : Push} {previous : Stream}
    (found : state.pushes push = some old) (stream : old.stream = some id)
    (located : state.streams id = some previous) (promise : Push) (row : Stream)
    (linked : promise.stream = some id) (kind : row.kind = previous.kind)
    (fields : row.requestFields = preparedPromise promise)
    (opened : row.receivingOpen = true → previous.receivingOpen = true) :
    PushContext c (Http3Engine.putStream (Http3Engine.putPush state push promise) id row) := by
  constructor
  · intro sid existing rowFound
    simp only [Http3Engine.putStream, Http3Engine.putPush] at rowFound
    by_cases equal : sid = id
    · subst sid
      simp only [↓reduceIte, Option.some.injEq] at rowFound
      subst existing
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro other pushed open_
        exact (valid.row located).1 other (kind ▸ pushed) (opened open_)
      · intro client other pushed
        have oldKind := (valid.reference client found stream).2 previous located
        have same : other = push := by simpa only [oldKind, Kind.push.injEq] using (kind.symm.trans pushed).symm
        subst other
        exact ⟨promise, by simp [Http3Engine.putStream, Http3Engine.putPush], linked, fields⟩
      · intro client prefixKind
        exact (valid.row located).2.2.1 client (kind ▸ prefixKind)
      · intro prefixKind
        exact (valid.row located).2.2.2 (kind ▸ prefixKind)
    · simp only [equal, ↓reduceIte] at rowFound
      have rowValid := valid.row rowFound
      refine ⟨rowValid.1, ?_, rowValid.2.2⟩
      intro client other pushed
      obtain ⟨p, pFound, pStream, prepared⟩ := rowValid.2.1 client other pushed
      by_cases same : other = push
      · subst other
        rw [found] at pFound
        cases pFound
        have identity : sid = id := by simpa using pStream.symm.trans stream
        exact False.elim (equal identity)
      · exact ⟨p, by simpa [Http3Engine.putStream, Http3Engine.putPush, same] using pFound,
          pStream, prepared⟩
  · intro client other p pFound sid pStream
    simp only [Http3Engine.putStream, Http3Engine.putPush] at pFound
    by_cases same : other = push
    · subst other
      simp only [↓reduceIte, Option.some.injEq] at pFound
      subst p
      have identity : sid = id := by simpa using pStream.symm.trans linked
      subst sid
      refine ⟨(valid.reference client found stream).1, ?_⟩
      intro existing rowFound
      simp only [Http3Engine.putStream, ↓reduceIte, Option.some.injEq] at rowFound
      subst existing
      exact kind.trans ((valid.reference client found stream).2 previous located)
    · simp only [same, ↓reduceIte] at pFound
      have reference := valid.reference client pFound pStream
      refine ⟨reference.1, ?_⟩
      intro existing rowFound
      by_cases equal : sid = id
      · subst sid
        have oldKind := (valid.reference client found stream).2 previous located
        have samePush : other = push := by simpa only [oldKind, Kind.push.injEq] using (reference.2 previous located).symm
        exact False.elim (same samePush)
      · simp only [Http3Engine.putStream, Http3Engine.putPush, equal, ↓reduceIte] at rowFound
        exact reference.2 existing rowFound

#print axioms initial_push_context
#print axioms PushContext.keep
#print axioms PushContext.putPushDefault
#print axioms PushContext.updateLinked

end Http3Engine.Refinement

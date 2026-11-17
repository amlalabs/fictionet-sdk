import Http3EngineSpec.PushContextLifecycle

namespace Http3Engine.Refinement

theorem PushContext.attachFresh {c : Config} {state : Connection} (valid : PushContext c state)
    (client : c.role = .client) (id push : Nat) (promise : Push) (row : Stream)
    (unused : ProviderNoRetainedAlias state id)
    (fresh : ((state.pushes push).getD { firstSeen := state.now }).stream = none)
    (peerName : id % 4 = 3) (linked : promise.stream = some id)
    (kind : row.kind = .push push) (fields : row.requestFields = preparedPromise promise) :
    PushContext c (Http3Engine.putStream (Http3Engine.putPush state push promise) id row) := by
  constructor
  · intro sid existing found
    simp only [Http3Engine.putStream, Http3Engine.putPush] at found
    by_cases equal : sid = id
    · subst sid
      simp only [↓reduceIte, Option.some.injEq] at found
      subst existing
      refine ⟨fun _ _ _ => client, ?_, ?_⟩
      · intro _ other pushed
        have same : other = push := by simpa [kind] using pushed.symm
        subst other
        exact ⟨promise, by simp [Http3Engine.putStream, Http3Engine.putPush], linked, fields⟩
      · simp [kind]
    · simp only [equal, ↓reduceIte] at found
      have rowValid := valid.row found
      refine ⟨rowValid.1, ?_, rowValid.2.2⟩
      intro _ other pushed
      obtain ⟨previous, pFound, stream, prepared⟩ := rowValid.2.1 client other pushed
      by_cases same : other = push
      · subst other
        simp only [pFound, Option.getD_some] at fresh
        rw [fresh] at stream
        cases stream
      · exact ⟨previous, by simpa [Http3Engine.putStream, Http3Engine.putPush, same] using pFound,
          stream, prepared⟩
  · intro _ other previous found sid stream
    simp only [Http3Engine.putStream, Http3Engine.putPush] at found
    by_cases same : other = push
    · subst other
      simp only [↓reduceIte, Option.some.injEq] at found
      subst previous
      have equal : sid = id := by simpa using stream.symm.trans linked
      subst sid
      refine ⟨peerName, ?_⟩
      intro existing located
      simp only [Http3Engine.putStream, ↓reduceIte, Option.some.injEq] at located
      subst existing
      exact kind
    · simp only [same, ↓reduceIte] at found
      have reference := valid.reference client found stream
      refine ⟨reference.1, ?_⟩
      intro existing located
      have different : sid ≠ id := by
        intro equal
        subst sid
        exact unused other previous found stream
      simp only [Http3Engine.putStream, Http3Engine.putPush, different, ↓reduceIte] at located
      exact reference.2 existing located

theorem PushContext.peerOpen {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (provider : ProviderPeerStream c id) (fresh : ProviderFreshStream state id) :
    PushContext c (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · have opened := valid.putOther id { kind := .request, isLocal := false }
          (by intro push; simp) (by simp) (fun _ => fresh.2)
        split
        · exact opened.cancelStream id .requestRejected true
        · exact opened
      · rename_i notBad notServer notClient
        apply valid.putOther id { kind := .prefix, isLocal := false, sendingOpen := false }
        · intro push; simp
        · intro client _
          have parity := provider.2
          simp only [client, ite_true] at parity
          omega
        · exact fun _ => fresh.2

theorem PushContext.peerPrefix {c : Config} {state : Connection} (valid : PushContext c state)
    (id kind : Nat) (stop : Bool) : PushContext c (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i prefixKind
      have isPrefix : row.kind = .prefix := Classical.not_not.mp prefixKind
      have unused : c.role = .client → ProviderNoRetainedAlias state id := by
        intro client
        exact valid.unlinkedRow client found (by simp [isPrefix])
      have peerName : c.role = .client → id % 4 = 3 :=
        fun client => (valid.row found).2.2.1 client (Or.inl isPrefix)
      split
      · split
        · exact valid
        · exact valid.putOther id { row with kind := .control } (by simp) (by simp) unused
      · split
        · exact valid
        · rename_i notServer
          have client : c.role = .client := by cases role : c.role <;> simp_all
          exact valid.putOther id { row with kind := .pushPrefix } (by simp)
            (by intro endpoint _; exact peerName endpoint) unused (by simp [client])
      · split
        · exact valid
        · exact valid.putOther id { row with kind := .encoder } (by simp) (by simp) unused
      · split
        · exact valid
        · exact valid.putOther id { row with kind := .decoder } (by simp) (by simp) unused
      · exact valid.putOther id { row with kind := .ignored } (by simp) (by simp) unused

theorem PushContext.peerPushId {c : Config} {state : Connection} (valid : PushContext c state)
    (id push : Nat) : PushContext c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i admissible
      have kind : row.kind = .pushPrefix := Classical.not_not.mp (not_or.mp admissible).1
      have client : c.role = .client := Classical.not_not.mp (not_or.mp admissible).2
      split
      · exact valid
      · dsimp only
        generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · rename_i unusedPush
          have noStream : previous.stream = none := Classical.not_not.mp unusedPush
          have linked := valid.attachFresh client id push { previous with stream := some id }
            { row with kind := .push push, requestFields := preparedPromise previous }
            (valid.unlinkedRow client found (by simp [kind]))
            (by simpa [previousEq] using noStream)
            ((valid.row found).2.2.1 client (Or.inr kind)) rfl rfl rfl
          have counted : PushContext c
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then
                    repairFields (normalize ((previous.fields.getD []).map fun f => f))
                  else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            simpa only [PushContext, Http3Engine.putStream, Http3Engine.putPush,
              preparedPromise, List.map_id_fun', _root_.id] using linked
          split
          · exact counted.cancelStream id .requestCancelled
          · exact counted

#print axioms PushContext.attachFresh
#print axioms PushContext.peerOpen
#print axioms PushContext.peerPrefix
#print axioms PushContext.peerPushId

end Http3Engine.Refinement

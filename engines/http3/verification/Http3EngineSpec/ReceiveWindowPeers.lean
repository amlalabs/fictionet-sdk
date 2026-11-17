import Http3EngineSpec.ReceiveWindowFinish

namespace Http3Engine.Refinement

theorem ReceiveWindow.peerOpen {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (id : Nat)
    (fresh : ProviderFreshStream state id) : ReceiveWindow c (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · have openedContext := context.putOther id { kind := .request, isLocal := false }
          (by intro push; simp) (by simp) (fun _ => fresh.2)
        split
        · exact ((valid.outside id).putStream _).cancelStream openedContext .requestRejected true
        · rename_i accepted
          apply valid.putStream
          intro _
          constructor
          · intro _ _ bound announced
            have outside : ¬ bound ≤ id := fun covered => accepted ⟨bound, announced, covered⟩
            omega
          · intro _ push kind
            cases kind
      · apply valid.putStream
        exact WindowRow.other c _ _ id _ (by simp) (by simp)

theorem ReceiveWindow.peerPrefix {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id kind : Nat) (stop : Bool) :
    ReceiveWindow c (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · exact valid
        · apply valid.putStream
          exact WindowRow.other c _ _ id _ (by simp) (by simp)
      · split
        · exact valid
        · apply valid.putStream
          exact WindowRow.other c _ _ id _ (by simp) (by simp)
      · split
        · exact valid
        · apply valid.putStream
          exact WindowRow.other c _ _ id _ (by simp) (by simp)
      · split
        · exact valid
        · apply valid.putStream
          exact WindowRow.other c _ _ id _ (by simp) (by simp)
      · apply valid.putStream
        exact WindowRow.other c _ _ id _ (by simp) (by simp)

theorem ReceiveWindow.peerPushId {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (id push : Nat) :
    ReceiveWindow c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i admitted
      have kind : row.kind = .pushPrefix := Classical.not_not.mp (not_or.mp admitted).1
      have client : c.role = .client := Classical.not_not.mp (not_or.mp admitted).2
      split
      · exact valid
      · dsimp only
        generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · rename_i unused
          have noStream : previous.stream = none := Classical.not_not.mp unused
          let nextRow : Stream := { row with
            kind := .push push
            requestFields := if previous.repaired then
                repairFields (normalize ((previous.fields.getD []).map fun field => field))
              else normalize ((previous.fields.getD []).map fun field => field) }
          let counted := { Http3Engine.putStream
            (Http3Engine.putPush state push { previous with stream := some id }) id nextRow
            with pushCount := state.pushCount + if previous.fields = none then 1 else 0 }
          have numbered := valid.putPushUnlinked context push { previous with stream := some id }
            (by simpa [previousEq] using noStream)
          have linked := context.attachFresh client id push { previous with stream := some id }
            { row with kind := .push push, requestFields := preparedPromise previous }
            (context.unlinkedRow client found (by simp [kind]))
            (by simpa [previousEq] using noStream)
            ((context.row found).2.2.1 client (Or.inr kind)) rfl rfl rfl
          have countedContext : PushContext c counted := by
            simpa only [counted, nextRow, PushContext, Http3Engine.putStream, Http3Engine.putPush,
              preparedPromise, List.map_id_fun', _root_.id] using linked
          split
          · have outside : WindowOutside c counted id := (numbered.outside id).putStream nextRow
            exact outside.cancelStream countedContext .requestCancelled
          · rename_i accepted
            have active : previous.cancelled = false := by
              simpa using (not_or.mp accepted).1
            have below : BelowGoaway state.sentGoaway push := by
              intro bound announced
              have outside := (not_or.mp accepted).2
              by_contra over
              exact outside ⟨bound, announced, by omega⟩
            apply numbered.putStream id nextRow
            intro _
            constructor
            · intro server
              simp [client] at server
            · intro _ other same
              have equal : push = other := by simpa [nextRow] using same
              subst other
              refine ⟨below, ?_⟩
              intro promise present
              simp only [Http3Engine.putPush, ↓reduceIte, Option.some.injEq] at present
              subst promise
              exact active

#print axioms ReceiveWindow.peerOpen
#print axioms ReceiveWindow.peerPushId

end Http3Engine.Refinement

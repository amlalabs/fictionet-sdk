import Http3EngineSpec.PromiseGrantInput

namespace Http3Engine.Refinement

theorem PromiseGrant.peerOpen {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) : PromiseGrant c (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply PromiseGrant.cancelStream
          exact valid
        · exact valid
      · exact valid

theorem PromiseGrant.peerPrefix {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id kind : Nat) (stop : Bool) :
    PromiseGrant c (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · split
        · exact valid
        · exact valid
      · split
        · exact valid
        · exact valid
      · split
        · exact valid
        · exact valid
      · split
        · exact valid
        · exact valid
      · exact valid

/-- A client's push stream names an identity within its sent MAX_PUSH_ID;
`peerPushId` checks that bound before recording the stream. -/
theorem PromiseGrant.peerPushId {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id push : Nat) : PromiseGrant c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i placed
      have client : c.role = .client := not_not.mp (not_or.mp placed).2
      split
      · exact valid
      · rename_i permitted
        have allowance : ∃ bound, state.sentMaximumPush = some bound ∧ push ≤ bound :=
          not_not.mp (not_or.mp (not_or.mp permitted).2).1
        dsimp only
        generalize (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · have counted : PromiseGrant c
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            apply valid.putPush push { previous with stream := some id }
            · intro server
              simp [client] at server
            · intro _
              exact ⟨fun opened => absurd opened (Option.some_ne_none id), fun _ => allowance⟩
          split
          · exact counted.cancelStream id .requestCancelled
          · exact counted

theorem PromiseGrant.receiveReset {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (error : Error) : PromiseGrant c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      exact valid
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply PromiseGrant.cancelStream
          apply PromiseGrant.abandon
          exact valid
        · split
          · apply PromiseGrant.emit
            apply PromiseGrant.abandon
            exact valid
          · split
            · apply PromiseGrant.abandon
              exact valid
            · split
              · apply PromiseGrant.emit
                apply PromiseGrant.cancelStream
                apply PromiseGrant.abandon
                exact valid
              · apply PromiseGrant.cancelStream
                apply PromiseGrant.abandon
                exact valid

theorem PromiseGrant.receiveStop {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (error : Error) : PromiseGrant c (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : PromiseGrant c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        exact valid
      split
      · apply PromiseGrant.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply PromiseGrant.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PromiseGrant.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PromiseGrant.peerOpen
#print axioms PromiseGrant.peerPushId
#print axioms PromiseGrant.receiveReset
#print axioms PromiseGrant.receiveStop

end Http3Engine.Refinement

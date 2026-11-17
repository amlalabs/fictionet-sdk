import Http3EngineSpec.PushBoundInput

namespace Http3Engine.Refinement

theorem PushBound.peerOpen {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) : PushBound c (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply PushBound.cancelStream
          exact valid
        · exact valid
      · exact valid

theorem PushBound.peerPrefix {c : Config} {state : Connection} (valid : PushBound c state)
    (id kind : Nat) (stop : Bool) :
    PushBound c (Http3Engine.peerPrefix c state id kind stop) := by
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

theorem PushBound.peerPushId {c : Config} {state : Connection} (valid : PushBound c state)
    (id push : Nat) : PushBound c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i permitted
        have allowance : ∃ bound, state.sentMaximumPush = some bound ∧ push ≤ bound := by
          exact not_not.mp (not_or.mp (not_or.mp permitted).2).1
        have within : push < grantedPushes state := by
          obtain ⟨bound, maximum, below⟩ := allowance
          simp only [grantedPushes, maximum]
          omega
        dsimp only
        generalize (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · have counted : PushBound c
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            exact valid.putPush push { previous with stream := some id }
              (by intro _ _; exact within)
          split
          · exact counted.cancelStream id .requestCancelled
          · exact counted

theorem PushBound.receiveReset {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (error : Error) : PushBound c (Http3Engine.receiveReset c state id error) := by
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
        · apply PushBound.cancelStream
          apply PushBound.abandon
          exact valid
        · split
          · apply PushBound.emit
            apply PushBound.abandon
            exact valid
          · split
            · apply PushBound.abandon
              exact valid
            · split
              · apply PushBound.emit
                apply PushBound.cancelStream
                apply PushBound.abandon
                exact valid
              · apply PushBound.cancelStream
                apply PushBound.abandon
                exact valid

theorem PushBound.receiveStop {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (error : Error) : PushBound c (Http3Engine.receiveStop c state id error) := by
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
      have sent : PushBound c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        exact valid
      split
      · apply PushBound.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply PushBound.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PushBound.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PushBound.peerOpen
#print axioms PushBound.receiveReset
#print axioms PushBound.receiveStop

end Http3Engine.Refinement


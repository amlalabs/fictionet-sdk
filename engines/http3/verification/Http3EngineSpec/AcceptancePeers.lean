import Http3EngineSpec.AcceptanceControl

namespace Http3Engine.Refinement

theorem AcceptanceState.peerOpen {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) : AcceptanceState floor (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid.connectionError _
  · split
    · exact valid.connectionError _
    · split
      · split
        · apply AcceptanceState.cancelStream
          exact valid
        · exact valid
      · exact valid

theorem AcceptanceState.peerPrefix {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id kind : Nat) (stop : Bool) :
    AcceptanceState floor (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid.connectionError _
  · rename_i row found
    split
    · exact valid.connectionError _
    · split
      · split
        · exact valid.connectionError _
        · exact valid
      · split
        · exact valid.connectionError _
        · exact valid
      · split
        · exact valid.connectionError _
        · exact valid
      · split
        · exact valid.connectionError _
        · exact valid
      · apply AcceptanceState.emit
        exact valid

theorem AcceptanceState.peerPushId {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id push : Nat) : AcceptanceState floor (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid.connectionError _
  · rename_i row found
    split
    · exact valid.connectionError _
    · split
      · exact valid.connectionError _
      · dsimp only
        generalize (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid.connectionError _
        · have counted : AcceptanceState floor
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            exact valid
          split
          · exact counted.cancelStream c id .requestCancelled
          · exact counted

theorem AcceptanceState.receiveReset {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (error : Error) : AcceptanceState floor (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid.connectionError _
    case «prefix» | pushPrefix | ignored =>
      exact valid
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply AcceptanceState.cancelStream
          apply AcceptanceState.abandon
          exact valid
        · split
          · apply AcceptanceState.emit
            apply AcceptanceState.abandon
            exact valid
          · split
            · apply AcceptanceState.abandon
              exact valid
            · split
              · apply AcceptanceState.emit
                apply AcceptanceState.cancelStream
                apply AcceptanceState.abandon
                exact valid
              · apply AcceptanceState.cancelStream
                apply AcceptanceState.abandon
                exact valid

theorem AcceptanceState.receiveStop {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (error : Error) : AcceptanceState floor (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid.connectionError _
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : AcceptanceState floor (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply AcceptanceState.emit
        exact valid
      split
      · apply AcceptanceState.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply AcceptanceState.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply AcceptanceState.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms AcceptanceState.peerOpen
#print axioms AcceptanceState.receiveReset
#print axioms AcceptanceState.receiveStop

end Http3Engine.Refinement

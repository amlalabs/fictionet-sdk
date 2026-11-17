import Http3EngineSpec.SettingsInput

namespace Http3Engine.Refinement

theorem SettingsState.peerOpen {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) : SettingsState c (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply SettingsState.cancelStream
          exact valid
        · exact valid
      · exact valid

theorem SettingsState.peerPrefix {c : Config} {state : Connection} (valid : SettingsState c state)
    (id kind : Nat) (stop : Bool) :
    SettingsState c (Http3Engine.peerPrefix c state id kind stop) := by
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

theorem SettingsState.peerPushId {c : Config} {state : Connection} (valid : SettingsState c state)
    (id push : Nat) : SettingsState c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · dsimp only
        generalize (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · have counted : SettingsState c
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            exact valid
          split
          · exact counted.cancelStream id .requestCancelled
          · exact counted

theorem SettingsState.receiveReset {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (error : Error) : SettingsState c (Http3Engine.receiveReset c state id error) := by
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
        · apply SettingsState.cancelStream
          apply SettingsState.abandon
          exact valid
        · split
          · apply SettingsState.emit
            apply SettingsState.abandon
            exact valid
          · split
            · apply SettingsState.abandon
              exact valid
            · split
              · apply SettingsState.emit
                apply SettingsState.cancelStream
                apply SettingsState.abandon
                exact valid
              · apply SettingsState.cancelStream
                apply SettingsState.abandon
                exact valid

theorem SettingsState.receiveStop {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (error : Error) : SettingsState c (Http3Engine.receiveStop c state id error) := by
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
      have sent : SettingsState c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        exact valid
      split
      · apply SettingsState.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply SettingsState.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply SettingsState.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms SettingsState.peerOpen
#print axioms SettingsState.receiveReset
#print axioms SettingsState.receiveStop

end Http3Engine.Refinement

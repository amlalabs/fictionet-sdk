import Http3EngineSpec.ReceivingControl

namespace Http3Engine.Refinement

theorem ReceivingState.peerOpen {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) : ReceivingState (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply ReceivingState.cancelStream
          apply valid.putStream
          exact empty_received_declaration _ rfl
        · apply valid.putStream
          exact empty_received_declaration _ rfl
      · apply valid.putStream
        exact empty_received_declaration _ rfl

theorem ReceivingState.peerPrefix {state : Connection} (valid : ReceivingState state)
    (c : Config) (id kind : Nat) (stop : Bool) :
    ReceivingState (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · split
        · exact valid
        · apply valid.putStream
          exact declaration
      · split
        · exact valid
        · apply valid.putStream
          exact declaration
      · split
        · exact valid
        · apply valid.putStream
          exact declaration
      · split
        · exact valid
        · apply valid.putStream
          exact declaration
      · apply valid.putStream
        exact declaration

theorem ReceivingState.peerPushId {state : Connection} (valid : ReceivingState state)
    (c : Config) (id push : Nat) : ReceivingState (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · dsimp only
        generalize (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · have counted : ReceivingState
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            apply valid.putStream
            exact declaration
          split
          · exact counted.cancelStream c id .requestCancelled
          · exact counted

theorem ReceivingState.receiveReset {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (error : Error) : ReceivingState (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      apply valid.putStream
      exact declaration
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply ReceivingState.cancelStream
          apply ReceivingState.abandon
          apply valid.putStream
          split <;> exact declaration
        · split
          · apply ReceivingState.emit
            apply ReceivingState.abandon
            apply valid.putStream
            split <;> exact declaration
          · split
            · apply ReceivingState.abandon
              apply valid.putStream
              exact declaration
            · split
              · apply ReceivingState.emit
                apply ReceivingState.cancelStream
                apply ReceivingState.abandon
                apply valid.putStream
                exact declaration
              · apply ReceivingState.cancelStream
                apply ReceivingState.abandon
                apply valid.putStream
                exact declaration

theorem ReceivingState.receiveStop {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (error : Error) : ReceivingState (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : ReceivingState (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply valid.putStream
        exact declaration
      split
      · apply ReceivingState.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply ReceivingState.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply ReceivingState.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms ReceivingState.peerOpen
#print axioms ReceivingState.receiveReset
#print axioms ReceivingState.receiveStop

end Http3Engine.Refinement

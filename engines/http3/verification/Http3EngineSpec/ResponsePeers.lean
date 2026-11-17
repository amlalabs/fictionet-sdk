import Http3EngineSpec.ResponseControl
import Http3EngineSpec.AbortDispatchRefinement

namespace Http3Engine.Refinement

theorem ResponseState.peerOpen {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) : ResponseState (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply ResponseState.cancelStream
          apply valid.putStream
          exact empty_checked_receiving _ rfl
        · apply valid.putStream
          exact empty_checked_receiving _ rfl
      · apply valid.putStream
        exact empty_checked_receiving _ rfl

theorem ResponseState.peerPrefix {state : Connection} (valid : ResponseState state)
    (c : Config) (id kind : Nat) (stop : Bool) :
    ResponseState (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · rename_i prefixKind
      have absent : row.receiving.status = none := by
        by_contra known
        have message := declaration.message known
        have kind : row.kind = .prefix := Classical.not_not.mp prefixKind
        rcases message with request | ⟨push, pushed⟩ <;> simp_all
      have noTunnel : row.tunnel = false := by
        apply Bool.eq_false_iff.mpr
        intro tunneled
        have request := declaration.tunnelKind tunneled
        have prefixKind : row.kind = .prefix := Classical.not_not.mp prefixKind
        simp_all
      split
      · split
        · exact valid
        · apply valid.putStream
          exact CheckedReceiving.no_response _ absent (by simp [noTunnel]) declaration.fresh
      · split
        · exact valid
        · apply valid.putStream
          exact CheckedReceiving.no_response _ absent (by simp [noTunnel]) declaration.fresh
      · split
        · exact valid
        · apply valid.putStream
          exact CheckedReceiving.no_response _ absent (by simp [noTunnel]) declaration.fresh
      · split
        · exact valid
        · apply valid.putStream
          exact CheckedReceiving.no_response _ absent (by simp [noTunnel]) declaration.fresh
      · apply valid.putStream
        exact CheckedReceiving.no_response _ absent (by simp [noTunnel]) declaration.fresh

theorem ResponseState.peerPushId {state : Connection} (valid : ResponseState state)
    (c : Config) (id push : Nat) : ResponseState (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · rename_i prefixKind
      have absent : row.receiving.status = none := by
        by_contra known
        have message := declaration.message known
        have kind : row.kind = .pushPrefix := by tauto
        rcases message with request | ⟨push, pushed⟩ <;> simp_all
      have noTunnel : row.tunnel = false := by
        apply Bool.eq_false_iff.mpr
        intro tunneled
        have request := declaration.tunnelKind tunneled
        have prefixKind : row.kind = .pushPrefix := by tauto
        simp_all
      split
      · exact valid
      · dsimp only
        generalize (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · have counted : ResponseState
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            apply valid.putStream
            exact CheckedReceiving.no_response _ absent (by simp [noTunnel]) declaration.fresh
          split
          · exact counted.cancelStream c id .requestCancelled
          · exact counted

theorem ResponseState.receiveReset {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (error : Error) : ResponseState (Http3Engine.receiveReset c state id error) := by
  have actual := receive_reset_refines c state id error
  generalize Http3Engine.receiveReset c state id error = next at actual ⊢
  cases actual with
  | idle => exact valid
  | control | qpack => exact valid
  | prefixStream row found _ _ => exact valid.putStream id _ (valid id row found).shut
  | message row found kind allowed meaning =>
    have changed : ResponseState (resetReceiveHalf c state id row) :=
      (valid.putStream id _ (valid id row found).reset).abandon c id
    unfold resetMessageEffect
    split
    · exact changed.cancelStream c id .connect
    · split
      · exact changed
      · split
        · exact changed
        · split <;> exact changed.cancelStream c id _ _

theorem ResponseState.receiveStop {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (error : Error) : ResponseState (Http3Engine.receiveStop c state id error) := by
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
      have sent : ResponseState (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply valid.putStream
        exact declaration
      split
      · apply ResponseState.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply ResponseState.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply ResponseState.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms ResponseState.peerOpen
#print axioms ResponseState.receiveReset
#print axioms ResponseState.receiveStop

end Http3Engine.Refinement

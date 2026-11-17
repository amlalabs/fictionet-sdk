import Http3EngineSpec.PushCompletionLifecycle

namespace Http3Engine.Refinement

theorem DeliveredBy.peerOpen {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) :
    DeliveredBy known (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply DeliveredBy.cancelStream; exact valid
        · exact valid
      · exact valid

theorem DeliveredBy.peerPrefix {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id kind : Nat) (stop : Bool) :
    DeliveredBy known (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · split <;> exact valid
      · split <;> exact valid
      · split <;> exact valid
      · split <;> exact valid
      · exact valid

theorem DeliveredBy.peerPushId {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id push : Nat) :
    DeliveredBy known (Http3Engine.peerPushId c state id push) := by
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
        generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · have counted : DeliveredBy known
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then
                    repairFields (normalize ((previous.fields.getD []).map fun f => f))
                  else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            apply valid.putDefault push { previous with stream := some id }
            simp [← previousEq]
          split
          · exact counted.cancelStream c id .requestCancelled
          · exact counted

theorem DeliveredBy.receiveReset {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (error : Error) :
    DeliveredBy known (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply DeliveredBy.cancelStream
          apply DeliveredBy.abandon
          exact valid
        · split
          · apply DeliveredBy.emit
            apply DeliveredBy.abandon
            exact valid
          · split
            · apply DeliveredBy.abandon
              exact valid
            · split
              · apply DeliveredBy.emit
                apply DeliveredBy.cancelStream
                apply DeliveredBy.abandon
                exact valid
              · apply DeliveredBy.cancelStream
                apply DeliveredBy.abandon
                exact valid

theorem DeliveredBy.receiveStop {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (error : Error) :
    DeliveredBy known (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : DeliveredBy known (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := valid
      split
      · apply DeliveredBy.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply DeliveredBy.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply DeliveredBy.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms DeliveredBy.peerPushId
#print axioms DeliveredBy.receiveReset
#print axioms DeliveredBy.receiveStop

end Http3Engine.Refinement

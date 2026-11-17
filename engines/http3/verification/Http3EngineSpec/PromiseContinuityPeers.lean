import Http3EngineSpec.PromiseContinuityInput

namespace Http3Engine.Refinement

theorem PromiseContinuity.peerOpen (c : Config) (state : Connection) (id : Nat) :
    PromiseContinuity state (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact .keep rfl rfl rfl rfl
  · split
    · exact .keep rfl rfl rfl rfl
    · split
      · split
        · apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ id _ _)
          exact .keep rfl rfl rfl rfl
        · exact .keep rfl rfl rfl rfl
      · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.peerPrefix (c : Config) (state : Connection) (id kind : Nat) (stop : Bool) :
    PromiseContinuity state (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact .keep rfl rfl rfl rfl
  · split
    · exact .keep rfl rfl rfl rfl
    · split
      · split <;> exact .keep rfl rfl rfl rfl
      · split <;> exact .keep rfl rfl rfl rfl
      · split <;> exact .keep rfl rfl rfl rfl
      · split <;> exact .keep rfl rfl rfl rfl
      · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveReset (c : Config) (state : Connection) (id : Nat) (error : Error) :
    PromiseContinuity state (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact .keep rfl rfl rfl rfl
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact .keep rfl rfl rfl rfl
    case request | push =>
      dsimp only
      split
      · exact .keep rfl rfl rfl rfl
      · generalize peerCode c row error = code
        split
        · apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ _ _ _)
          apply PromiseContinuity.trans ?_ (PromiseContinuity.abandon c _ _)
          exact .keep rfl rfl rfl rfl
        · split
          · apply PromiseContinuity.trans ?_ (PromiseContinuity.emit _ _ _)
            apply PromiseContinuity.trans ?_ (PromiseContinuity.abandon c _ _)
            exact .keep rfl rfl rfl rfl
          · split
            · apply PromiseContinuity.trans ?_ (PromiseContinuity.abandon c _ _)
              exact .keep rfl rfl rfl rfl
            · split
              · apply PromiseContinuity.trans ?_ (PromiseContinuity.emit _ _ _)
                apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ _ _ _)
                apply PromiseContinuity.trans ?_ (PromiseContinuity.abandon c _ _)
                exact .keep rfl rfl rfl rfl
              · apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ _ _ _)
                apply PromiseContinuity.trans ?_ (PromiseContinuity.abandon c _ _)
                exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveStop (c : Config) (state : Connection) (id : Nat) (error : Error) :
    PromiseContinuity state (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact .keep rfl rfl rfl rfl
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact .keep rfl rfl rfl rfl
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : PromiseContinuity state (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) :=
        .keep rfl rfl rfl rfl
      split
      · apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ _ _ _)
        simpa only [changed, code, kind] using sent
      · split
        · apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ _ _ _)
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PromiseContinuity.trans ?_ (PromiseContinuity.rejectPush c _ _)
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PromiseContinuity.peerOpen
#print axioms PromiseContinuity.receiveReset
#print axioms PromiseContinuity.receiveStop

end Http3Engine.Refinement

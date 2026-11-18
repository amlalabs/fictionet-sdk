import Http3EngineSpec.PromiseContinuityMessages

namespace Http3Engine.Refinement

theorem PromiseContinuity.goawayStream (c : Config) (state : Connection) (bound id : Nat) :
    PromiseContinuity state (Http3Engine.goawayStream c state bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact .refl state
  · split
    · split
      · exact .cancelStream c state id .requestCancelled true
      · exact .refl state
    · split
      · exact .cancelStream c state id .requestCancelled
      · exact .refl state
    · exact .refl state

theorem PromiseContinuity.rejectPush (c : Config) (state : Connection) (push : Nat) :
    PromiseContinuity state (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact .refl state
  · rename_i previous found
    split
    · exact .refl state
    · have updated := PromiseContinuity.putPush state push { previous with cancelled := true }
        (by simp [found]) (by simp [found]) (by simp [found])
      have sent : PromiseContinuity state (if c.role = .server ∨ previous.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { previous with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { previous with cancelled := true }) := by
        split
        · exact updated.trans (PromiseContinuity.emitControl _ _)
        · exact updated
      dsimp only
      split
      · exact sent
      · exact sent.trans (PromiseContinuity.cancelStream c _ _ .requestCancelled)

theorem PromiseContinuity.controlFrame (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool) :
    PromiseContinuity state (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true, and_false, and_true, ite_false]
  case settings settings =>
    repeat' split
    all_goals exact .keep rfl rfl rfl rfl
  case goaway bound =>
    split
    · exact .keep rfl rfl rfl rfl
    · split
      · exact .keep rfl rfl rfl rfl
      · have cancelled := (PromiseContinuity.keep (before := state) (after := { state with peerGoaway := some bound })
          rfl rfl rfl rfl).trans
          (PromiseContinuity.fold _ (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
            (fun next sid => PromiseContinuity.goawayStream c next bound sid))
        apply PromiseContinuity.trans ?_ (PromiseContinuity.emit _ _ _)
        split
        · apply cancelled.trans (PromiseContinuity.fold _ _ _ ?_)
          intro next push
          split
          · exact .rejectPush c next push
          · exact .refl next
        · exact cancelled
  case maxPushId push =>
    split
    · exact .keep rfl rfl rfl rfl
    · split
      · exact .keep rfl rfl rfl rfl
      · split <;> exact .keep rfl rfl rfl rfl
  case cancelPush push =>
    split
    · exact .keep rfl rfl rfl rfl
    · generalize (if c.role = .server then state.peerMaximumPush else state.sentMaximumPush) = maximum
      split
      · exact .keep rfl rfl rfl rfl
      · split
        · exact .keep rfl rfl rfl rfl
        · split
          · exact .keep rfl rfl rfl rfl
          · have updated := PromiseContinuity.putPush state push
                { (state.pushes push).getD { firstSeen := state.now } with cancelled := true } rfl rfl (fun proof => proof)
            split
            · exact updated
            · exact updated.trans (PromiseContinuity.cancelStream c _ _ .requestCancelled)
  case unknown kind bytes =>
    simp only [receiveUnknown]
    repeat' split
    all_goals exact .keep rfl rfl rfl rfl
  all_goals repeat' split
  all_goals exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.sendGoaway (c : Config) (state : Connection) (id : Nat) :
    PromiseContinuity state (Http3Engine.sendGoaway c state id) := by
  classical
  unfold Http3Engine.sendGoaway
  have initial := PromiseContinuity.keep (before := state) (after := { state with sentGoaway := some id })
    rfl rfl rfl rfl
  have sent := initial.trans (PromiseContinuity.emitControl _ (.goaway id))
  split
  · apply sent.trans (PromiseContinuity.fold _ _ _ ?_)
    intro next push
    split
    · exact .rejectPush c next push
    · exact .refl next
  · apply sent.trans (PromiseContinuity.fold _ _ _ ?_)
    intro next sid
    split
    · split
      · exact .cancelStream c next sid .requestRejected true
      · exact .refl next
    · exact .refl next

#print axioms PromiseContinuity.controlFrame
#print axioms PromiseContinuity.sendGoaway

end Http3Engine.Refinement

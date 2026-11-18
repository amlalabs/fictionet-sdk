import Http3EngineSpec.CompletedClosedFields
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem CompletedClosed.goawayStream {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (bound id : Nat) : CompletedClosed c (Http3Engine.goawayStream c state bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact valid
  · split
    · split
      · exact valid.cancelStream id .requestCancelled true
      · exact valid
    · split
      · exact valid.cancelStream id .requestCancelled
      · exact valid
    · exact valid

theorem CompletedClosed.rejectPush {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (push : Nat) : CompletedClosed c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i previous found
    split
    · exact valid
    · have updated := valid.putDefault push { previous with cancelled := true }
        (by simp [found]) (by simp [found])
      have sent : CompletedClosed c (if c.role = .server ∨ previous.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { previous with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { previous with cancelled := true }) := by
        split
        · exact updated.emitControl _
        · exact updated
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled

theorem CompletedClosed.controlFrame {c : Config} {state : Connection} (valid : CompletedClosed c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (frame : Frame) (duplicates : Bool) :
    CompletedClosed c (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true, and_false, and_true, ite_false]
  case settings settings =>
    repeat' split
    all_goals first | exact valid | exact valid.keep found _ (fun opened => opened)
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show CompletedClosed c { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream bound sid)
        apply CompletedClosed.emit
        split
        · apply cancelled.fold
          intro next push good
          split
          · exact good.rejectPush push
          · exact good
        · exact cancelled
  case maxPushId push =>
    split
    · exact valid
    · split
      · exact valid
      · split <;> exact valid
  case cancelPush push =>
    split
    · exact valid
    · generalize (if c.role = .server then state.peerMaximumPush else state.sentMaximumPush) = maximum
      split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · have updated := valid.putDefault push
                { (state.pushes push).getD { firstSeen := state.now } with cancelled := true } (fun proof => proof) rfl
            split
            · exact updated
            · exact updated.cancelStream _ .requestCancelled
  case unknown kind bytes =>
    split
    · exact valid
    · split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
  all_goals repeat' split
  all_goals exact valid

theorem CompletedClosed.sendGoaway {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (bound : Nat) : CompletedClosed c (Http3Engine.sendGoaway c state bound) := by
  classical
  have announced : CompletedClosed c
      (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    CompletedClosed.emitControl (state := { state with sentGoaway := some bound }) valid _
  unfold Http3Engine.sendGoaway
  split
  · apply announced.fold
    intro next push good
    split
    · exact good.rejectPush push
    · exact good
  · apply announced.fold
    intro next id good
    split
    · split
      · exact good.cancelStream id .requestRejected true
      · exact good
    · exact good

#print axioms CompletedClosed.controlFrame
#print axioms CompletedClosed.sendGoaway

end Http3Engine.Refinement

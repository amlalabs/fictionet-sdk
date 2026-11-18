import Http3EngineSpec.PushContextFields
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushContext.goawayStream {c : Config} {state : Connection} (valid : PushContext c state)
    (bound id : Nat) : PushContext c (Http3Engine.goawayStream c state bound id) := by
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

theorem PushContext.rejectPush {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) : PushContext c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPushSame push row { row with cancelled := true } found rfl rfl
      have sent : PushContext c (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled

theorem PushContext.controlFrame {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (duplicates : Bool) :
    PushContext c (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true,
    and_false, and_true, ite_false]
  case settings entries =>
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · exact valid.keep found { row with settingsSeen := true } rfl rfl (fun open_ => open_)
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show PushContext c { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream bound sid)
        apply PushContext.emit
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
          · have updated := valid.putPushDefault push
                { (state.pushes push).getD { firstSeen := state.now } with cancelled := true } rfl rfl
            split
            · exact updated
            · exact updated.cancelStream _ .requestCancelled
  case unknown kind bytes =>
    split
    · exact valid
    · split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
  case data | headers | pushPromise => split <;> exact valid

#print axioms PushContext.goawayStream
#print axioms PushContext.rejectPush
#print axioms PushContext.controlFrame

end Http3Engine.Refinement

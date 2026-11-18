import Http3EngineSpec.ReceiveWindowPromise
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem WindowOutside.emitControl {c : Config} {state : Connection} {id : Nat}
    (valid : WindowOutside c state id) (frame : Frame) :
    WindowOutside c (Http3Engine.emitControl state frame) id := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem ReceiveWindow.goawayStream {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (bound id : Nat) :
    ReceiveWindow c (Http3Engine.goawayStream c state bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact valid
  · split
    · split
      · exact valid.cancelStream context id .requestCancelled true
      · exact valid
    · split
      · exact valid.cancelStream context id .requestCancelled
      · exact valid
    · exact valid

theorem ReceiveWindow.rejectPush {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (push : Nat) :
    ReceiveWindow c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i previous found
    split
    · exact valid
    · have updatedContext := context.putPushSame push previous { previous with cancelled := true } found rfl rfl
      cases linked : previous.stream with
      | none =>
        have updated := valid.putPushUnlinked context push { previous with cancelled := true }
          (by simp [found, linked])
        simpa only [linked, or_true, ↓reduceIte] using updated.emitControl (.cancelPush push)
      | some id =>
        have outside := valid.putPushOutside context push { previous with cancelled := true } found linked
        have sent : WindowOutside c (if c.role = .server ∨ previous.stream = none then
            Http3Engine.emitControl (Http3Engine.putPush state push { previous with cancelled := true }) (.cancelPush push)
            else Http3Engine.putPush state push { previous with cancelled := true }) id := by
          split
          · exact outside.emitControl _
          · exact outside
        have sentContext : PushContext c (if c.role = .server ∨ previous.stream = none then
            Http3Engine.emitControl (Http3Engine.putPush state push { previous with cancelled := true }) (.cancelPush push)
            else Http3Engine.putPush state push { previous with cancelled := true }) := by
          split
          · exact updatedContext.emitControl _
          · exact updatedContext
        simpa only [linked] using sent.cancelStream sentContext .requestCancelled

theorem ReceiveWindow.foldContext {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, ReceiveWindow c next → PushContext c next → ReceiveWindow c (step next id))
    (contexts : ∀ next id, PushContext c next → PushContext c (step next id)) :
    ReceiveWindow c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id rest ih => exact ih (preserved state id valid context) (contexts state id context)

theorem ReceiveWindow.controlFrame {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (duplicates : Bool) :
    ReceiveWindow c (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true, and_false, and_true, ite_false]
  case settings entries =>
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · exact valid.keep found { row with settingsSeen := true } rfl (fun opened => opened)
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show ReceiveWindow c { state with peerGoaway := some bound } from valid).foldContext
          context (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good links => good.goawayStream links bound sid)
          (fun next sid links => links.goawayStream bound sid)
        have cancelledContext := (show PushContext c { state with peerGoaway := some bound } from context).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid links => links.goawayStream bound sid)
        apply ReceiveWindow.emit
        split
        · apply cancelled.foldContext cancelledContext
          · intro next push good links
            split
            · exact good.rejectPush links push
            · exact good
          · intro next push links
            split
            · exact links.rejectPush push
            · exact links
        · exact cancelled
  case maxPushId push =>
    repeat' split
    all_goals exact valid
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
          · let previous := (state.pushes push).getD { firstSeen := state.now }
            have updatedContext := context.putPushDefault push { previous with cancelled := true } rfl rfl
            split
            · rename_i unlinked
              exact valid.putPushUnlinked context push _ unlinked
            · rename_i sid linked
              have outside : WindowOutside c
                  (Http3Engine.putPush state push { previous with cancelled := true }) sid := by
                cases present : state.pushes push with
                | none => simp [present] at linked
                | some old =>
                  exact valid.putPushOutside context push _ present (by simpa [previous, present] using linked)
              exact outside.cancelStream updatedContext .requestCancelled
  case unknown kind bytes =>
    repeat' split
    all_goals first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
  case data | headers | pushPromise => split <;> exact valid

#print axioms ReceiveWindow.rejectPush
#print axioms ReceiveWindow.controlFrame

end Http3Engine.Refinement

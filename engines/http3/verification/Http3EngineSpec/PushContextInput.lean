import Http3EngineSpec.PushContextControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushContext.processFrame {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (duplicates excess repair : Bool) :
    PushContext c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame found frame duplicates
  case request | push =>
    cases frame with
    | unknown kind bytes => dsimp only; split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
    | data bytes => exact valid.messageData found bytes
    | headers sec => exact valid.decodeFrameSection found (.headers sec) sec excess repair
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection found (.pushPromise pid sec) sec excess repair
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem PushContext.receiveFrame {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    PushContext c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · split
            · exact valid.oversizedHeaders found
            · split
              · dsimp only
                split
                · exact valid
                all_goals
                  apply PushContext.keep valid found
                  · rfl
                  · rfl
                  · exact fun open_ => open_
              · exact valid.processFrame found frame duplicates excess repair

theorem PushContext.receiveSectionRequired {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (push : Option Nat) (encoded : Nat) :
    PushContext c (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          all_goals
            apply PushContext.keep valid found
            · rfl
            · rfl
            · exact fun open_ => open_

theorem PushContext.receiveSectionPrefix {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    PushContext c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · apply PushContext.keep valid found
            · rfl
            · rfl
            · exact fun open_ => open_
    · exact valid

theorem PushContext.receiveSectionComplete {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    PushContext c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.keep found { row with pending := [] } rfl rfl (fun open_ => open_)
        have located : (Http3Engine.putStream state id { row with pending := [] }).streams id =
            some { row with pending := [] } := by simp [Http3Engine.putStream]
        split
        · exact cleared.oversizedHeaders located
        · exact cleared.processFrame located _ duplicates excess repair
    · exact valid

theorem PushContext.receiveSectionTooLarge {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) : PushContext c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders found

#print axioms PushContext.receiveFrame
#print axioms PushContext.receiveSectionComplete

end Http3Engine.Refinement

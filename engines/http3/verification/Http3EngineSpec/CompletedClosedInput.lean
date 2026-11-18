import Http3EngineSpec.CompletedClosedControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem CompletedClosed.processFrame {c : Config} {state : Connection} (valid : CompletedClosed c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (duplicates excess repair : Bool) :
    CompletedClosed c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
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

theorem CompletedClosed.receiveFrame {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    CompletedClosed c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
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
            · exact valid.oversizedHeaders id row
            · split
              · dsimp only
                split
                · exact valid
                exact valid.keep found _ (fun opened => opened)
              · exact valid.processFrame found frame duplicates excess repair

theorem CompletedClosed.receiveSectionRequired {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (push : Option Nat) (encoded : Nat) :
    CompletedClosed c (Http3Engine.receiveSectionRequired c state id push encoded) := by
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
          exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.receiveSectionPrefix {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    CompletedClosed c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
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
          · exact valid.keep found _ (fun opened => opened)
    · exact valid

theorem CompletedClosed.receiveSectionComplete {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    CompletedClosed c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.keep found { row with pending := [] } (fun opened => opened)
        have located : (Http3Engine.putStream state id { row with pending := [] }).streams id =
            some { row with pending := [] } := by simp [Http3Engine.putStream]
        split
        · exact cleared.oversizedHeaders id _
        · exact cleared.processFrame located _ duplicates excess repair
    · exact valid

theorem CompletedClosed.receiveSectionTooLarge {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) : CompletedClosed c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · exact valid.oversizedHeaders id _

theorem CompletedClosed.receiveFinish {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (context : PushContext c state) (id : Nat) : CompletedClosed c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid.putStreamClosed id _ rfl
      · split
        · exact valid.processFinish context found
        · split
          · exact valid
          · exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.resume {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (context : PushContext c state) (id : Nat) (duplicates excess repair : Bool) :
    CompletedClosed c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.keep found { row with pending := rest } (fun opened => opened)
        have contextNext := context.keep found { row with pending := rest } rfl rfl (fun opened => opened)
        have located : (Http3Engine.putStream state id { row with pending := rest }).streams id =
            some { row with pending := rest } := by simp [Http3Engine.putStream]
        cases first with
        | frame frame => exact advanced.processFrame located frame duplicates excess repair
        | finish => exact advanced.processFinish contextNext located
        | started _ | required _ => exact valid

#print axioms CompletedClosed.receiveFrame
#print axioms CompletedClosed.receiveSectionComplete
#print axioms CompletedClosed.resume

end Http3Engine.Refinement

import Http3EngineSpec.ReceiveWindowLifecycle

namespace Http3Engine.Refinement

theorem ReceiveWindow.processFrame {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (duplicates excess repair : Bool) :
    ReceiveWindow c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame context found frame duplicates
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> exact valid
    | data bytes => exact valid.messageData context found bytes
    | headers sec => exact valid.decodeFrameSection context found (.headers sec) sec excess repair
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection context found (.pushPromise pid sec) sec excess repair
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem ReceiveWindow.receiveFrame {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    ReceiveWindow c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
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
            · exact valid.oversizedHeaders context found
            · split
              · dsimp only
                split
                · apply ReceiveWindow.keep valid found
                  · rfl
                  · exact fun opened => opened
                · apply ReceiveWindow.keep valid found
                  · rfl
                  · exact fun opened => opened
              · exact valid.processFrame context found frame duplicates excess repair

theorem ReceiveWindow.receiveSectionRequired {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) (push : Option Nat) (encoded : Nat) :
    ReceiveWindow c (Http3Engine.receiveSectionRequired c state id push encoded) := by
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
          · apply ReceiveWindow.keep valid found
            · rfl
            · exact fun opened => opened
          · apply ReceiveWindow.keep valid found
            · rfl
            · exact fun opened => opened

theorem ReceiveWindow.receiveSectionPrefix {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    ReceiveWindow c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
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
          · apply ReceiveWindow.keep valid found
            · rfl
            · exact fun opened => opened
    · exact valid

theorem ReceiveWindow.receiveSectionComplete {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    ReceiveWindow c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.keep found { row with pending := [] } rfl (fun opened => opened)
        have clearedContext := context.keep found { row with pending := [] } rfl rfl (fun opened => opened)
        have located : (Http3Engine.putStream state id { row with pending := [] }).streams id =
            some { row with pending := [] } := by simp [Http3Engine.putStream]
        split
        · exact cleared.oversizedHeaders clearedContext located
        · exact cleared.processFrame clearedContext located _ duplicates excess repair
    · exact valid

theorem ReceiveWindow.receiveSectionTooLarge {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (id : Nat) :
    ReceiveWindow c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders context found

#print axioms ReceiveWindow.receiveFrame
#print axioms ReceiveWindow.receiveSectionComplete

end Http3Engine.Refinement

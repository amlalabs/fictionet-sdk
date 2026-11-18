import Http3EngineSpec.ReceivingControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem ReceivingState.decodeFrameSection {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (sec : Section)
    (excess repair : Bool) (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders c id row declaration
  · rename_i fields refs decoded
    split
    · exact valid
    · have acknowledged : ReceivingState (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders c id row fields repair declaration
      | pushPromise pid fieldSection => exact acknowledged.promiseFields c id pid fields repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid

theorem ReceivingState.processFrame {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame c id row frame duplicates declaration
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
    | data bytes => exact valid.messageData c id row bytes declaration
    | headers sec => exact valid.decodeFrameSection c id row (.headers sec) sec excess repair declaration
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection c id row (.pushPromise pid sec) sec excess repair declaration
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem ReceivingState.receiveFrame {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    ReceivingState (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · split
            · exact valid.oversizedHeaders c id row declaration
            · split
              · dsimp only
                split
                · exact valid.connectionError _
                apply valid.putStream; exact declaration
              · exact valid.processFrame c id row frame duplicates excess repair declaration

theorem ReceivingState.receiveSectionRequired {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (push : Option Nat) (encoded : Nat) :
    ReceivingState (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid.connectionError _
          apply valid.putStream; exact declaration

theorem ReceivingState.receiveSectionPrefix {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    ReceivingState (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · apply valid.putStream
            exact declaration
    · exact valid

theorem ReceivingState.receiveSectionComplete {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    ReceivingState (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] } declaration
        split
        · exact cleared.oversizedHeaders c id _ declaration
        · exact cleared.processFrame c id _ _ duplicates excess repair declaration
    · exact valid

theorem ReceivingState.receiveSectionTooLarge {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) : ReceivingState (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders c id row (valid id row found)

theorem ReceivingState.processFinish {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (row : Stream) (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply valid.putStream
    exact declaration
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply ReceivingState.cancelStream
        apply valid.putStream
        exact declaration
      · split
        · apply ReceivingState.cancelStream
          apply valid.putStream
          exact declaration
        · apply ReceivingState.emit
          first
          | (apply valid.putStream; exact declaration)
          | (split <;> apply valid.putStream <;> exact declaration)

theorem ReceivingState.receiveFinish {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) : ReceivingState (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · apply valid.putStream
        exact declaration
      · split
        · exact valid.processFinish c id row declaration
        · split
          · exact valid
          · apply valid.putStream
            exact declaration

theorem ReceivingState.resume {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (duplicates excess repair : Bool) :
    ReceivingState (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.putStream id { row with pending := rest } declaration
        cases first with
        | frame frame => exact advanced.processFrame c id _ frame duplicates excess repair declaration
        | finish => exact advanced.processFinish c id _ declaration
        | started _ | required _ => exact valid

#print axioms ReceivingState.receiveFrame
#print axioms ReceivingState.receiveSectionComplete
#print axioms ReceivingState.receiveFinish
#print axioms ReceivingState.resume

end Http3Engine.Refinement

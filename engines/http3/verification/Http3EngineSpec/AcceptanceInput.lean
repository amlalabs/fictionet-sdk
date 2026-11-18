import Http3EngineSpec.AcceptanceControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem AcceptanceState.decodeFrameSection {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (sec : Section)
    (excess repair : Bool) :
    AcceptanceState floor (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid.connectionError _
  · exact valid.oversizedHeaders c id row
  · rename_i fields refs decoded
    split
    · exact valid.connectionError _
    · have acknowledged : AcceptanceState floor (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders c id row fields repair
      | pushPromise pid fieldSection => exact acknowledged.promiseFields c id pid fields repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid.connectionError _

theorem AcceptanceState.processFrame {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    :
    AcceptanceState floor (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame c id row frame duplicates
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid.connectionError _ | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
    | data bytes => exact valid.messageData c id row bytes
    | headers sec => exact valid.decodeFrameSection c id row (.headers sec) sec excess repair
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid.connectionError _
      · split
        · exact valid.connectionError _
        · exact valid.decodeFrameSection c id row (.pushPromise pid sec) sec excess repair
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid.connectionError _
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid.connectionError _

theorem AcceptanceState.receiveFrame {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    AcceptanceState floor (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid.connectionError _
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid.connectionError _
        · split
          · exact valid.connectionError _
          · split
            · exact valid.oversizedHeaders c id row
            · split
              · dsimp only
                split
                · exact valid.connectionError _
                · exact valid
              · exact valid.processFrame c id row frame duplicates excess repair

theorem AcceptanceState.receiveSectionRequired {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (push : Option Nat) (encoded : Nat) :
    AcceptanceState floor (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid.connectionError _
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid.connectionError _
      · split
        · exact valid.connectionError _
        · split
          · exact valid.connectionError _
          · exact valid

theorem AcceptanceState.receiveSectionPrefix {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    AcceptanceState floor (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · split
        · exact valid.connectionError _
        · split
          · exact valid.connectionError _
          · exact valid
    · exact valid

theorem AcceptanceState.receiveSectionComplete {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    AcceptanceState floor (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] }
        split
        · exact cleared.oversizedHeaders c id _
        · exact cleared.processFrame c id _ _ duplicates excess repair
    · exact valid

theorem AcceptanceState.receiveSectionTooLarge {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) : AcceptanceState floor (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders c id row

theorem AcceptanceState.processFinish {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (row : Stream) :
    AcceptanceState floor (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid.connectionError _
  case «prefix» | pushPrefix | ignored =>
    exact valid
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply AcceptanceState.cancelStream
        exact valid
      · split
        · apply AcceptanceState.cancelStream
          exact valid
        · apply AcceptanceState.emit
          first
          | (exact valid)
          | (split <;> exact valid)

theorem AcceptanceState.receiveFinish {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) : AcceptanceState floor (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact (valid.putStream _ _).connectionError _
      · split
        · exact valid.processFinish c id row
        · split
          · exact valid
          · exact valid

theorem AcceptanceState.resume {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (c : Config) (id : Nat) (duplicates excess repair : Bool) :
    AcceptanceState floor (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.putStream id { row with pending := rest }
        cases first with
        | frame frame => exact advanced.processFrame c id _ frame duplicates excess repair
        | finish => exact advanced.processFinish c id _
        | started _ | required _ => exact valid

#print axioms AcceptanceState.receiveFrame
#print axioms AcceptanceState.receiveSectionComplete
#print axioms AcceptanceState.receiveFinish
#print axioms AcceptanceState.resume

end Http3Engine.Refinement

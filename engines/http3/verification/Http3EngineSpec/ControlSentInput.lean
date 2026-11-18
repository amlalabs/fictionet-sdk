import Http3EngineSpec.ControlSentControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem ControlSent.decodeFrameSection (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (row : Stream) (frame : Frame) (sec : Section) (excess repair : Bool)
    (found : state.streams id = some row) :
    ControlSent c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders c id row found
  · rename_i fields refs decoded
    split
    · exact valid
    · have acknowledged : ControlSent c (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      have same : (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }).streams id = some row := by
        split <;> exact found
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders c id row fields repair same
      | pushPromise pid fieldSection => exact acknowledged.promiseFields c id pid fields repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid

theorem ControlSent.processFrame (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    (found : state.streams id = some row) :
    ControlSent c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame c id row frame duplicates found
  case request | push =>
    cases frame with
    | unknown kind bytes => dsimp only; split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
    | data bytes => exact valid.messageData c id row bytes found
    | headers sec => exact valid.decodeFrameSection c id row (.headers sec) sec excess repair found
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection c id row (.pushPromise pid sec) sec excess repair found
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem ControlSent.receiveFrame (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    ControlSent c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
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
            · exact valid.oversizedHeaders c id row found
            · split
              · dsimp only
                split
                · exact valid
                exact valid.update found _ (by simp [SameControl])
              · exact valid.processFrame c id row frame duplicates excess repair found

theorem ControlSent.receiveSectionRequired (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (push : Option Nat) (encoded : Nat) :
    ControlSent c (Http3Engine.receiveSectionRequired c state id push encoded) := by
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
          exact valid.update found _ (by simp [SameControl])

theorem ControlSent.receiveSectionPrefix (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    ControlSent c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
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
          · exact valid.update found _ (by simp [SameControl])
    · exact valid

theorem ControlSent.receiveSectionComplete (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    ControlSent c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.update found { row with pending := [] } (by simp [SameControl])
        split
        · exact cleared.oversizedHeaders c id _ (put_found _ _ _)
        · exact cleared.processFrame c id _ _ duplicates excess repair (put_found _ _ _)
    · exact valid

theorem ControlSent.receiveSectionTooLarge (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) : ControlSent c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders c id row found

theorem ControlSent.processFinish (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (row : Stream) (found : state.streams id = some row) :
    ControlSent c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid.connectionError _
  case «prefix» | pushPrefix | ignored => exact valid.update found _ (by simp [SameControl, kind])
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply ControlSent.cancelStream
        exact valid.update found _ (by simp [SameControl, kind])
      · split
        · apply ControlSent.cancelStream
          exact valid.update found _ (by simp [SameControl, kind])
        · apply ControlSent.emit
          first
          | exact valid.update found _ (by simp [SameControl, kind])
          | (split <;> exact valid.update found _ (by simp [SameControl, kind]))

theorem ControlSent.receiveFinish (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) : ControlSent c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact (valid.update found _ (by simp [SameControl])).connectionError _
      · split
        · exact valid.processFinish c id row found
        · split
          · exact valid
          · exact valid.update found _ (by simp [SameControl])

theorem ControlSent.resume (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (duplicates excess repair : Bool) :
    ControlSent c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.update found { row with pending := rest } (by simp [SameControl])
        cases first with
        | frame frame => exact advanced.processFrame c id _ frame duplicates excess repair (put_found _ _ _)
        | finish => exact advanced.processFinish c id _ (put_found _ _ _)
        | started _ | required _ => exact valid

theorem ControlSent.receiveReset (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (error : Error) : ControlSent c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid.connectionError _
    case «prefix» | pushPrefix | ignored => exact valid.update found _ (by simp [SameControl, kind])
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply ControlSent.cancelStream
          apply ControlSent.abandon
          exact valid.update found _ (by simp [SameControl, kind])
        · split
          · apply ControlSent.emit
            apply ControlSent.abandon
            exact valid.update found _ (by simp [SameControl, kind])
          · split
            · apply ControlSent.abandon
              exact valid.update found _ (by simp [SameControl, kind])
            · split
              · apply ControlSent.emit
                apply ControlSent.cancelStream
                apply ControlSent.abandon
                exact valid.update found _ (by simp [SameControl, kind])
              · apply ControlSent.cancelStream
                apply ControlSent.abandon
                exact valid.update found _ (by simp [SameControl, kind])

theorem ControlSent.receiveStop (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (error : Error) : ControlSent c (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid.connectionError _
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : ControlSent c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) :=
        valid.update found _ (by simp [SameControl])
      split
      · apply ControlSent.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply ControlSent.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply ControlSent.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms ControlSent.receiveFrame
#print axioms ControlSent.receiveFinish
#print axioms ControlSent.receiveReset
#print axioms ControlSent.receiveStop

end Http3Engine.Refinement

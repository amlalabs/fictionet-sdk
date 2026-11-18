import Http3EngineSpec.CriticalRoutingControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem CriticalRouting.decodeFrameSection {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (sec : Section)
    (excess repair : Bool) (routing : CriticalRow state id row) :
    CriticalRouting (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders c id row
  · rename_i fields refs decoded
    split
    · exact valid
    · have acknowledged : CriticalRouting (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      dsimp only
      cases frame with
      | headers fieldSection =>
        apply acknowledged.messageHeaders c id row fields repair
        by_cases zero : sec.required = 0 <;> simpa [zero, CriticalRow] using routing
      | pushPromise pid fieldSection => exact acknowledged.promiseFields c id pid fields repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid

theorem CriticalRouting.processFrame {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    (routing : CriticalRow state id row) :
    CriticalRouting (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame c id row frame duplicates routing
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
    | data bytes => exact valid.messageData c id row bytes routing
    | headers sec => exact valid.decodeFrameSection c id row (.headers sec) sec excess repair routing
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection c id row (.pushPromise pid sec) sec excess repair routing
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem CriticalRouting.receiveFrame {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    CriticalRouting (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · split
            · exact valid.oversizedHeaders c id row
            · split
              · dsimp only
                split
                · exact valid.connectionError _
                apply valid.putStream; exact routing
              · exact valid.processFrame c id row frame duplicates excess repair routing

theorem CriticalRouting.receiveSectionRequired {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (push : Option Nat) (encoded : Nat) :
    CriticalRouting (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid.connectionError _
          apply valid.putStream; exact routing

theorem CriticalRouting.receiveSectionPrefix {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    CriticalRouting (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · apply valid.putStream
            exact routing
    · exact valid

theorem CriticalRouting.receiveSectionComplete {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    CriticalRouting (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] } routing
        split
        · exact cleared.oversizedHeaders c id _
        · exact cleared.processFrame c id _ _ duplicates excess repair routing
    · exact valid

theorem CriticalRouting.receiveSectionTooLarge {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) : CriticalRouting (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders c id row

theorem CriticalRouting.processFinish {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (row : Stream) :
    CriticalRouting (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply valid.putStream
    exact CriticalRow.closed _ _ _ rfl
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply CriticalRouting.cancelStream
        apply valid.putStream
        exact CriticalRow.closed _ _ _ rfl
      · split
        · apply CriticalRouting.cancelStream
          apply valid.putStream
          exact CriticalRow.closed _ _ _ rfl
        · apply CriticalRouting.emit
          first
          | (apply valid.putStream; exact CriticalRow.closed _ _ _ rfl)
          | (split <;> apply valid.putStream <;> exact CriticalRow.closed _ _ _ rfl)

theorem CriticalRouting.receiveFinish {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) : CriticalRouting (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · apply valid.putStream
        exact CriticalRow.closed _ _ _ rfl
      · split
        · exact valid.processFinish c id row
        · split
          · exact valid
          · apply valid.putStream
            exact routing

theorem CriticalRouting.resume {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (duplicates excess repair : Bool) :
    CriticalRouting (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.putStream id { row with pending := rest } routing
        cases first with
        | frame frame => exact advanced.processFrame c id _ frame duplicates excess repair routing
        | finish => exact advanced.processFinish c id _
        | started _ | required _ => exact valid

theorem CriticalRouting.receiveReset {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (error : Error) : CriticalRouting (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      apply valid.putStream
      exact CriticalRow.closed _ _ _ rfl
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply CriticalRouting.cancelStream
          apply CriticalRouting.abandon
          apply valid.putStream
          exact CriticalRow.closed _ _ _ rfl
        · split
          · apply CriticalRouting.emit
            apply CriticalRouting.abandon
            apply valid.putStream
            exact CriticalRow.closed _ _ _ rfl
          · split
            · apply CriticalRouting.abandon
              apply valid.putStream
              exact CriticalRow.closed _ _ _ rfl
            · split
              · apply CriticalRouting.emit
                apply CriticalRouting.cancelStream
                apply CriticalRouting.abandon
                apply valid.putStream
                exact CriticalRow.closed _ _ _ rfl
              · apply CriticalRouting.cancelStream
                apply CriticalRouting.abandon
                apply valid.putStream
                exact CriticalRow.closed _ _ _ rfl

theorem CriticalRouting.receiveStop {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (error : Error) : CriticalRouting (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : CriticalRouting (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply valid.putStream
        exact routing
      split
      · apply CriticalRouting.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply CriticalRouting.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply CriticalRouting.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms CriticalRouting.receiveFrame
#print axioms CriticalRouting.receiveFinish
#print axioms CriticalRouting.receiveReset
#print axioms CriticalRouting.receiveStop

end Http3Engine.Refinement

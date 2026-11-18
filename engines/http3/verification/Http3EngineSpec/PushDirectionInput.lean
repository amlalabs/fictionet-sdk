import Http3EngineSpec.PushDirectionControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushDirection.decodeFrameSection {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) (frame : Frame) (sec : Section) (excess repair : Bool)
    (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · rename_i fields refs decoded
    split
    · exact valid
    · have acknowledged : PushDirection c (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders id row fields repair direction
      | pushPromise pid fieldSection => exact acknowledged.promiseFields id pid fields repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid

theorem PushDirection.processFrame {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool) (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame id row frame duplicates direction
  case request | push =>
    cases frame with
    | unknown kind bytes => dsimp only; split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
    | data bytes => exact valid.messageData id row bytes direction
    | headers sec => exact valid.decodeFrameSection id row (.headers sec) sec excess repair direction
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection id row (.pushPromise pid sec) sec excess repair direction
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem PushDirection.receiveFrame {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    PushDirection c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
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
                exact valid.putStream _ _ direction
              · exact valid.processFrame id row frame duplicates excess repair direction

theorem PushDirection.receiveSectionRequired {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (push : Option Nat) (encoded : Nat) :
    PushDirection c (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          exact valid.putStream _ _ direction

theorem PushDirection.receiveSectionPrefix {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    PushDirection c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    split
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · exact valid.putStream _ _ direction
    · exact valid

theorem PushDirection.receiveSectionComplete {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    PushDirection c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] } direction
        split
        · exact cleared.oversizedHeaders id _
        · exact cleared.processFrame id _ _ duplicates excess repair direction
    · exact valid

theorem PushDirection.receiveSectionTooLarge {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) : PushDirection c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders id row

theorem PushDirection.processFinish {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind <;> simp only [ClientPushRow, kind] at direction
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply valid.putStream
    simpa only [ClientPushRow] using direction
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply PushDirection.cancelStream
        exact valid.putStream _ _ direction
      · split
        · apply PushDirection.cancelStream
          exact valid.putStream _ _ direction
        · apply PushDirection.emit
          first
          | exact valid.putStream _ _ direction
          | (split <;> exact valid.putStream _ _ direction)

theorem PushDirection.receiveFinish {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) : PushDirection c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    split
    · exact valid
    · split
      · exact valid.putStream _ _ direction
      · split
        · exact valid.processFinish id row direction
        · split
          · exact valid
          · exact valid.putStream _ _ direction

theorem PushDirection.resume {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (duplicates excess repair : Bool) :
    PushDirection c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.putStream id { row with pending := rest } direction
        cases first with
        | frame frame => exact advanced.processFrame id _ frame duplicates excess repair direction
        | finish => exact advanced.processFinish id _ direction
        | started _ | required _ => exact valid

theorem PushDirection.receiveReset {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (error : Error) : PushDirection c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    cases kind : row.kind <;> simp only [ClientPushRow, kind] at direction
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      apply valid.putStream
      simpa only [ClientPushRow] using direction
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply PushDirection.cancelStream
          apply PushDirection.abandon
          exact valid.putStream _ _ direction
        · split
          · apply PushDirection.emit
            apply PushDirection.abandon
            exact valid.putStream _ _ direction
          · split
            · apply PushDirection.abandon
              exact valid.putStream _ _ direction
            · split
              · apply PushDirection.emit
                apply PushDirection.cancelStream
                apply PushDirection.abandon
                exact valid.putStream _ _ direction
              · apply PushDirection.cancelStream
                apply PushDirection.abandon
                exact valid.putStream _ _ direction

theorem PushDirection.receiveStop {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (error : Error) : PushDirection c (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : PushDirection c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) :=
        valid.putStream _ _ (ClientPushRow.closed _ _ rfl)
      split
      · apply PushDirection.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply PushDirection.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PushDirection.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PushDirection.receiveFrame
#print axioms PushDirection.receiveFinish
#print axioms PushDirection.receiveReset
#print axioms PushDirection.receiveStop

end Http3Engine.Refinement

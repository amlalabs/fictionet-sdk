import Http3EngineSpec.PushDeclarationsLifecycle
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushDeclarations.processFrame {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (row : Stream) (frame : Frame)
    (duplicates excess repair : Bool) :
    PushDeclarations c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame id row frame duplicates
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
    | data bytes => exact valid.messageData id row bytes
    | headers sec => exact valid.decodeFrameSection id row (.headers sec) sec excess repair
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection id row (.pushPromise pid sec) sec excess repair
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem PushDeclarations.receiveFrame {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    PushDeclarations c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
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
                split <;> exact valid
              · exact valid.processFrame id row frame duplicates excess repair

theorem PushDeclarations.receiveSectionRequired {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (push : Option Nat) (encoded : Nat) :
    PushDeclarations c (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  repeat' split
  all_goals exact valid

theorem PushDeclarations.receiveSectionPrefix {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    PushDeclarations c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  repeat' split
  all_goals exact valid

theorem PushDeclarations.receiveSectionComplete {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    PushDeclarations c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared : PushDeclarations c (Http3Engine.putStream state id { row with pending := [] }) := valid
        split
        · exact cleared.oversizedHeaders id _
        · exact cleared.processFrame id _ _ duplicates excess repair
    · exact valid

theorem PushDeclarations.receiveSectionTooLarge {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) :
    PushDeclarations c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders id row

theorem PushDeclarations.processFinish {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (row : Stream) :
    PushDeclarations c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact valid
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply PushDeclarations.cancelStream; exact valid
      · split
        · apply PushDeclarations.cancelStream; exact valid
        · apply PushDeclarations.emit
          first
          | exact valid
          | (split
             · exact valid
             · rename_i previous foundPush
               apply PushDeclarations.putPushSame
               · exact valid
               all_goals
                 simp only [Http3Engine.putStream] at foundPush
                 simp [Http3Engine.putStream, foundPush])

theorem PushDeclarations.receiveFinish {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) :
    PushDeclarations c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid.processFinish id row
        · split <;> exact valid

theorem PushDeclarations.resume {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (duplicates excess repair : Bool) :
    PushDeclarations c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced : PushDeclarations c (Http3Engine.putStream state id { row with pending := rest }) := valid
        cases first with
        | frame frame => exact advanced.processFrame id _ frame duplicates excess repair
        | finish => exact advanced.processFinish id _
        | started _ | required _ => exact valid

theorem PushDeclarations.receiveReset {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (error : Error) :
    PushDeclarations c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply PushDeclarations.cancelStream
          apply PushDeclarations.abandon
          exact valid
        · split
          · apply PushDeclarations.emit
            apply PushDeclarations.abandon
            exact valid
          · split
            · apply PushDeclarations.abandon; exact valid
            · split
              · apply PushDeclarations.emit
                apply PushDeclarations.cancelStream
                apply PushDeclarations.abandon
                exact valid
              · apply PushDeclarations.cancelStream
                apply PushDeclarations.abandon
                exact valid

theorem PushDeclarations.receiveStop {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (error : Error) :
    PushDeclarations c (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : PushDeclarations c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := valid
      split
      · apply PushDeclarations.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply PushDeclarations.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PushDeclarations.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PushDeclarations.processFinish
#print axioms PushDeclarations.resume
#print axioms PushDeclarations.receiveStop

end Http3Engine.Refinement

import Http3EngineSpec.PushContextInput

namespace Http3Engine.Refinement

theorem PushContext.processFinish {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) :
    PushContext c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply PushContext.keep valid found <;> simp [kind]
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply PushContext.cancelStream
        apply PushContext.keep valid found <;> simp [kind]
      · split
        · apply PushContext.cancelStream
          apply PushContext.keep valid found <;> simp [kind]
        · have completed := valid.keep found
            { row with receivingOpen := false, receiving := { row.receiving with phase := .finished, complete := true } }
            rfl rfl (by simp)
          simp only [kind] at completed
          apply PushContext.emit
          first
          | exact completed
          | (split
             · exact completed
             · rename_i previous located
               exact completed.putPushSame _ previous _ located rfl rfl)

theorem PushContext.receiveFinish {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) : PushContext c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · apply PushContext.keep valid found
        · rfl
        · rfl
        · simp
      · split
        · exact valid.processFinish found
        · split
          · exact valid
          · apply PushContext.keep valid found
            · rfl
            · rfl
            · exact fun open_ => open_

theorem PushContext.resume {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (duplicates excess repair : Bool) :
    PushContext c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.keep found { row with pending := rest } rfl rfl (fun open_ => open_)
        have located : (Http3Engine.putStream state id { row with pending := rest }).streams id =
            some { row with pending := rest } := by simp [Http3Engine.putStream]
        cases first with
        | frame frame => exact advanced.processFrame located frame duplicates excess repair
        | finish => exact advanced.processFinish located
        | started _ | required _ => exact valid

theorem PushContext.receiveReset {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (error : Error) : PushContext c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      apply PushContext.keep valid found <;> simp [kind]
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply PushContext.cancelStream
          apply PushContext.abandon
          apply PushContext.keep valid found <;> simp [kind]
        · split
          · apply PushContext.emit
            apply PushContext.abandon
            apply PushContext.keep valid found <;> simp [kind]
          · split
            · apply PushContext.abandon
              apply PushContext.keep valid found <;> simp [kind]
            · split
              · apply PushContext.emit
                apply PushContext.cancelStream
                apply PushContext.abandon
                apply PushContext.keep valid found <;> simp [kind]
              · apply PushContext.cancelStream
                apply PushContext.abandon
                apply PushContext.keep valid found <;> simp [kind]

theorem PushContext.receiveStop {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (error : Error) : PushContext c (Http3Engine.receiveStop c state id error) := by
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
      have sent : PushContext c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply PushContext.emit
        exact valid.keep found _ rfl rfl (fun open_ => open_)
      split
      · apply PushContext.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply PushContext.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PushContext.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PushContext.processFinish
#print axioms PushContext.resume
#print axioms PushContext.receiveReset
#print axioms PushContext.receiveStop

end Http3Engine.Refinement

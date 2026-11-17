import Http3EngineSpec.ReceiveWindowInput

namespace Http3Engine.Refinement

theorem ReceiveWindow.processFinish {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) :
    ReceiveWindow c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply ReceiveWindow.keep valid found <;> simp [kind]
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply ReceiveWindow.cancelStream
        · apply ReceiveWindow.keep valid found <;> simp [kind]
        · apply PushContext.keep context found <;> simp [kind]
      · split
        · apply ReceiveWindow.cancelStream
          · apply ReceiveWindow.keep valid found <;> simp [kind]
          · apply PushContext.keep context found <;> simp [kind]
        · apply ReceiveWindow.emit
          first
          | (apply ReceiveWindow.keep valid found <;> simp [kind])
          | (split
             · apply ReceiveWindow.keep valid found <;> simp [kind]
             · rename_i previous foundPush
               apply ReceiveWindow.updatePush
               · apply ReceiveWindow.keep valid found <;> simp [kind]
               · exact foundPush
               · exact fun active => active)

theorem ReceiveWindow.receiveFinish {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (id : Nat) :
    ReceiveWindow c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · apply ReceiveWindow.keep valid found
        · rfl
        · simp
      · split
        · exact valid.processFinish context found
        · split
          · exact valid
          · apply ReceiveWindow.keep valid found
            · rfl
            · exact fun opened => opened

theorem ReceiveWindow.resume {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (id : Nat) (duplicates excess repair : Bool) :
    ReceiveWindow c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.keep found { row with pending := rest } rfl (fun opened => opened)
        have advancedContext := context.keep found { row with pending := rest } rfl rfl (fun opened => opened)
        have located : (Http3Engine.putStream state id { row with pending := rest }).streams id =
            some { row with pending := rest } := by simp [Http3Engine.putStream]
        cases first with
        | frame frame => exact advanced.processFrame advancedContext located frame duplicates excess repair
        | finish => exact advanced.processFinish advancedContext located
        | started _ | required _ => exact valid

theorem ReceiveWindow.receiveReset {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (id : Nat) (error : Error) :
    ReceiveWindow c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      apply ReceiveWindow.keep valid found <;> simp [kind]
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply ReceiveWindow.cancelStream
          · apply ReceiveWindow.abandon
            apply ReceiveWindow.keep valid found <;> simp [kind]
          · apply PushContext.abandon
            apply PushContext.keep context found <;> simp [kind]
        · split
          · apply ReceiveWindow.emit
            apply ReceiveWindow.abandon
            apply ReceiveWindow.keep valid found <;> simp [kind]
          · split
            · apply ReceiveWindow.abandon
              apply ReceiveWindow.keep valid found <;> simp [kind]
            · split
              · apply ReceiveWindow.emit
                apply ReceiveWindow.cancelStream
                · apply ReceiveWindow.abandon
                  apply ReceiveWindow.keep valid found <;> simp [kind]
                · apply PushContext.abandon
                  apply PushContext.keep context found <;> simp [kind]
              · apply ReceiveWindow.cancelStream
                · apply ReceiveWindow.abandon
                  apply ReceiveWindow.keep valid found <;> simp [kind]
                · apply PushContext.abandon
                  apply PushContext.keep context found <;> simp [kind]

theorem ReceiveWindow.receiveStop {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (id : Nat) (error : Error) :
    ReceiveWindow c (Http3Engine.receiveStop c state id error) := by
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
      have sent : ReceiveWindow c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply ReceiveWindow.emit
        exact valid.keep found _ rfl (fun opened => opened)
      have sentContext : PushContext c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply PushContext.emit
        exact context.keep found _ rfl rfl (fun opened => opened)
      split
      · have cancelled := sent.cancelStream sentContext id .connect
        simpa only [changed, code, kind] using cancelled
      · split
        · have cancelled := sent.cancelStream sentContext id .requestCancelled (code == .requestRejected)
          simpa only [changed, code, kind] using cancelled
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply ReceiveWindow.rejectPush
               · simpa only [changed, code, kind] using sent
               · simpa only [changed, code, kind] using sentContext
             · simpa only [changed, code, kind] using sent)

#print axioms ReceiveWindow.processFinish
#print axioms ReceiveWindow.resume
#print axioms ReceiveWindow.receiveReset
#print axioms ReceiveWindow.receiveStop

end Http3Engine.Refinement

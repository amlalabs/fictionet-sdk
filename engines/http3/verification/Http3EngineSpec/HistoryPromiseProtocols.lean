import Http3EngineSpec.HistoryContext

namespace Http3Engine.Refinement

theorem promise_recorded_with_history (connection : Http3Spec.ConnState)
    (history : List Http3Spec.PushReception) (push : Nat) (fields : List FieldLine) (recover : Bool) :
    promiseRecorded { connection with receivedPushes := history } push fields recover =
      { promiseRecorded connection push fields recover with receivedPushes := history } := by
  cases found : connection.promised.find? (fun previous => previous.1 == push) <;>
    simp [promiseRecorded, found]


theorem promise_next_with_history (connection : Http3Spec.ConnState)
    (history : List Http3Spec.PushReception) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (push : Nat) (block : Bytes) (fields : List FieldLine) (recover : Bool)
    (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false) :
    (Http3Spec.step { connection with receivedPushes := history } (.response message)
      (.decodedFrame wire fields recover)).next.1 =
      { (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)).next.1 with
        receivedPushes := history } := by
  rw [promise_full_next _ message wire push block fields recover bounded parsed notTunnel,
    promise_full_next connection message wire push block fields recover bounded parsed notTunnel,
    promise_protocol_connection _ message push block fields recover bounded,
    promise_protocol_connection connection message push block fields recover bounded]
  split
  · rfl
  · exact promise_recorded_with_history connection history push fields recover


theorem promise_effect_allowed_base (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (push : Nat) (block : Bytes) (fields : List FieldLine) (recover : Bool)
    (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false) (outcome : Http3Spec.Outcome)
    (selected : outcome = .ok ∨ outcome = .connError .generalProtocolError ∨ outcome = .streamError .messageError)
    (allowed : Http3Spec.Allowed
      (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) outcome) :
    Http3Spec.Allowed (promiseVerdict connection message push block fields recover) outcome := by
  rw [Http3Spec.step_checked_stream _ _ (.decodedFrame wire fields recover) trivial] at allowed
  simp only [Http3Spec.refreshStream, Http3Spec.checkedStreamStep, Http3Spec.streamStep,
    actual_promise_verdict connection message wire push block fields recover bounded parsed,
    Http3Spec.checkPushResult,
    (promise_protocol_errors connection message push block fields recover bounded notTunnel).2.2] at allowed
  rcases selected with rfl | rfl | rfl
  all_goals simpa only [Http3Spec.Allowed, Http3Spec.CanSendCode] using allowed


theorem promise_protocol_at_history {c : Config} {state next : Connection}
    {connection : Http3Spec.ConnState} {history : List Http3Spec.PushReception}
    (empty : connection.receivedPushes = [])
    {parent push : Nat} {message : Http3Spec.MsgState} {wire : Http3Spec.RawFrame}
    {block : Bytes} {fields : List FieldLine} {recover : Bool}
    (clean : ∀ reception ∈ history,
      (Http3Spec.deferredPushCheck (promiseRecorded connection push fields recover).promised reception).1 = [])
    (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false)
    (joined : PromiseProtocolRefines c state parent push connection message wire fields recover next) :
    PromiseProtocolRefines c state parent push
      { connection with receivedPushes := history } message wire fields recover next := by
  have permission (outcome : Http3Spec.Outcome)
      (selected : outcome = .ok ∨ outcome = .connError .generalProtocolError ∨ outcome = .streamError .messageError)
      (allowed : Http3Spec.Allowed
        (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) outcome) :
      Http3Spec.Allowed (Http3Spec.step { connection with receivedPushes := history }
        (.response message) (.decodedFrame wire fields recover)) outcome := by
    have simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code := by
      rcases selected with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
    apply promise_full_allowed _ message wire push block fields recover bounded parsed notTunnel outcome simple
    have restored : ∀ reception ∈ history,
        (Http3Spec.deferredPushCheck (promiseRecorded { connection with receivedPushes := history }
          push fields recover).promised reception).1 = [] := by
      simpa only [promise_recorded_with_history] using clean
    apply promise_history_allowed _ message push block fields recover bounded restored outcome simple
    have cleared : { connection with receivedPushes := [] } = connection := by
      cases connection
      simp_all
    simpa only [cleared] using promise_effect_allowed_base _ message wire push block fields recover bounded parsed notTunnel outcome selected allowed
  refine ⟨?_, joined.live⟩
  have nextSame := promise_next_with_history connection history message wire push block fields recover
    bounded parsed notTunnel
  cases joined.effect with
  | ignored discarded next allowed =>
      exact .ignored discarded (nextSame.trans (congrArg (fun connection : Http3Spec.ConnState =>
        { connection with receivedPushes := history }) next)) (permission _ (Or.inl rfl) allowed)
  | duplicate allowed => exact .duplicate (permission _ (Or.inr (Or.inl rfl)) allowed)
  | malformed allowed => exact .malformed (permission _ (Or.inr (Or.inr rfl)) allowed)
  | delivered next usable active allowed =>
      apply PromiseProtocolEffect.delivered _ usable active (permission _ (Or.inl rfl) allowed)
      exact nextSame.trans ((congrArg (fun value : Http3Spec.ConnState =>
        { value with receivedPushes := history }) next).trans
          (promise_recorded_with_history connection history push fields recover).symm)
  | refused next refused allowed cancellation binding code =>
      refine .refused ?_ refused (permission _ (Or.inl rfl) allowed) ?_ binding code
      · exact nextSame.trans ((congrArg (fun value : Http3Spec.ConnState =>
          { value with receivedPushes := history }) next).trans
            (promise_recorded_with_history connection history push fields recover).symm)
      · simpa only [promise_recorded_with_history, Http3Spec.ClientMayCancelPush] using cancellation

#print axioms promise_recorded_with_history
#print axioms promise_next_with_history
#print axioms promise_effect_allowed_base
#print axioms promise_protocol_at_history

theorem promise_protocol_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {parent push : Nat} {message : Http3Spec.MsgState} {wire : Http3Spec.RawFrame}
    {block : Bytes} {fields : List FieldLine} {recover : Bool}
    (client : c.role = .client) (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false)
    (joined : PromiseProtocolRefines c state parent push (promiseSnapshot c state) message wire fields recover next) :
    PromiseProtocolRefines c state parent push
      { promiseSnapshot c state with receivedPushes := history } message wire fields recover next :=
  promise_protocol_at_history rfl (historyValid.recorded client push fields recover)
    bounded parsed notTunnel joined

#print axioms promise_protocol_restore_history

end Http3Engine.Refinement

import Http3EngineSpec.PromiseProtocolRules

namespace Http3Engine.Refinement

open Classical

def LivePushDeferredClear (c : Config) (state : Connection) : Prop :=
  ∀ id push row, state.streams id = some row → row.receivingOpen = true → row.kind = .push push →
    ∀ interim, (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
      ⟨push, receivingMeaning row interim, false⟩).1 = []

inductive PromiseProtocolEffect (c : Config) (state : Connection) (parent push : Nat)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (fields : List FieldLine) (recover : Bool) : Connection → Prop where
  | ignored (discarded : DiscardedPush state push)
      (next : (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)).next.1 = connection)
      (allowed : Http3Spec.Allowed
      (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) .ok) :
      PromiseProtocolEffect c state parent push connection message wire fields recover state
  | duplicate (allowed : Http3Spec.Allowed
      (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) (.connError .generalProtocolError)) :
      PromiseProtocolEffect c state parent push connection message wire fields recover (connectionError state .general)
  | malformed (allowed : Http3Spec.Allowed
      (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) (.streamError .messageError)) :
      PromiseProtocolEffect c state parent push connection message wire fields recover (cancelStream c state parent .message)
  | delivered
      (next : (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)).next.1 =
        promiseRecorded connection push fields recover)
      (usable : promiseUsable c state push fields recover = true)
      (active : ((state.pushes push).getD { firstSeen := state.now }).cancelled = false)
      (allowed : Http3Spec.Allowed
      (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) .ok) :
      PromiseProtocolEffect c state parent push connection message wire fields recover
        (promiseDelivery c state parent push fields recover)
  | refused
      (next : (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)).next.1 =
        promiseRecorded connection push fields recover)
      (refused : promiseUsable c state push fields recover = false ∨
        ((state.pushes push).getD { firstSeen := state.now }).cancelled = true)
      (allowed : Http3Spec.Allowed
      (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) .ok)
      (cancellation : Http3Spec.ClientMayCancelPush (promiseRecorded connection push fields recover) push)
      (binding : ∀ id, ((state.pushes push).getD { firstSeen := state.now }).stream = some id →
        id % 4 = 3 ∧ ∀ row, state.streams id = some row → row.kind = .push push)
      (code : Http3Spec.CanSendCode .client (.stopSending .push) false false .requestCancelled) :
      PromiseProtocolEffect c state parent push connection message wire fields recover
        (promiseRefusal c state push fields recover)

/-- Full receive permission and the exact promise effect are paired with
a check on all surviving live pushed responses. The latter uses retained
post-transition declarations, rather than erasing possible late obligations. -/
structure PromiseProtocolRefines (c : Config) (state : Connection) (parent push : Nat)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (fields : List FieldLine) (recover : Bool) (next : Connection) : Prop where
  effect : PromiseProtocolEffect c state parent push connection message wire fields recover next
  live : LivePushDeferredClear c next

theorem promise_protocol_effect {c : Config} {state next : Connection} {parent push : Nat}
    {connection : Http3Spec.ConnState} {message : Http3Spec.MsgState} {block : Bytes}
    {fields : List FieldLine} {recover : Bool}
    (selected : PromiseRefines c state parent push connection message block fields recover next)
    (wire : Http3Spec.RawFrame)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (context : PushContext c state) (client : c.role = .client) (role : connection.role = c.role)
    (bounded : VarInt push) (granted : Http3Spec.beyondMaxPushId connection.maxPushId push = false)
    (notTunnel : message.tunnel = false) (history : connection.receivedPushes = []) :
    PromiseProtocolEffect c state parent push connection message wire fields recover next := by
  have extras := promise_no_push_errors connection message push block fields recover bounded history
  have noConnection := promise_no_required_connection connection message push block fields recover bounded granted notTunnel
  have next := congrArg Prod.fst (promise_full_next connection message wire push block fields recover bounded parsed notTunnel)
  have ok (clean : (promiseVerdict connection message push block fields recover).must = []) :
      Http3Spec.Allowed (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) .ok :=
    promise_full_allowed connection message wire push block fields recover bounded parsed notTunnel .ok
      (Or.inl rfl) ⟨clean, extras⟩
  have bad (error : Http3Spec.msgErr ∈ (promiseVerdict connection message push block fields recover).must ++
      (promiseVerdict connection message push block fields recover).may) :
      Http3Spec.Allowed (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover))
        (.streamError .messageError) :=
    promise_full_allowed connection message wire push block fields recover bounded parsed notTunnel _
      (Or.inr (Or.inr ⟨_, rfl⟩)) ⟨Or.inl error, noConnection, extras.1⟩
  cases selected with
  | ignored discarded clean same => exact .ignored discarded (next.trans same) (ok clean)
  | duplicate error =>
    apply PromiseProtocolEffect.duplicate
    apply promise_full_allowed connection message wire push block fields recover bounded parsed notTunnel _
      (Or.inr (Or.inl ⟨_, rfl⟩))
    exact Or.inl (List.mem_append_right _ error)
  | oversized error => exact .malformed (bad (List.mem_append_right _ error))
  | malformed error => exact .malformed (bad error)
  | delivered clean same usable active => exact .delivered (next.trans same) usable active (ok clean)
  | refused clean same refused =>
    refine .refused (next.trans same) refused (ok clean) (promise_recorded_cancel connection push fields recover (role.trans client) bounded granted)
      ?_ Http3Spec.client_push_stop_code
    intro id linked
    cases found : state.pushes push with
    | none => simp [found] at linked
    | some promise =>
      have link : promise.stream = some id := by simpa [found] using linked
      exact context.reference client found link

theorem promise_protocol_refines {c : Config} {state : Connection}
    (encoding : EncodingState state) (responses : ResponseState state) (received : ReceivingState state)
    (context : PushContext c state) (declarations : PushDeclarations c state)
    (parent push : Nat) (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (block : Bytes) (fields : List FieldLine) (recover : Bool)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (view : PromiseView c state push connection) (client : c.role = .client) (bounded : VarInt push)
    (granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
    (notTunnel : message.tunnel = false) (history : connection.receivedPushes = []) :
    PromiseProtocolRefines c state parent push connection message wire fields recover
      (promiseFields c state parent push fields recover) := by
  constructor
  · apply promise_protocol_effect
      (promiseFields_refines c state parent push connection message block fields recover view client bounded granted notTunnel)
      wire parsed context client view.role bounded
    · obtain ⟨maximum, present, limit⟩ := granted
      simp [view.maximum, present, Http3Spec.beyondMaxPushId, Nat.not_lt_of_ge limit]
    · exact notTunnel
    · exact history
  · intro id other row found live kind interim
    exact promise_live_deferred encoding responses received context declarations client parent push fields recover bounded
      found live kind interim

#print axioms promise_protocol_effect
#print axioms promise_protocol_refines

end Http3Engine.Refinement

import Http3EngineSpec.PromiseProtocol

namespace Http3Engine.Refinement

/-- Active declarations agree with the protocol history. Retired IDs keep
their history only in the protocol, together with the explicit discard fact. -/
structure PromiseView (c : Config) (state : Connection) (push : Nat)
    (connection : Http3Spec.ConnState) : Prop where
  role : connection.role = c.role
  maximum : connection.maxPushId = state.sentMaximumPush
  limit : connection.receiveFieldLimit = (settingsValues c.localSettings).fields
  schemes : connection.schemes.mandatoryAuthority =
    fun scheme => @decide (c.http.mandatoryAuthority scheme) (Classical.propDecidable _)
  policy : connection.pushRules = pushRules c
  discarded : push ∈ connection.discardedPushIds ↔ DiscardedPush state push
  history : ¬ DiscardedPush state push →
    (connection.promised.find? (fun entry => entry.1 == push)).map Prod.snd =
      (((state.pushes push).getD { firstSeen := state.now }).fields).map protocolFields

noncomputable def promiseUsable (c : Config) (state : Connection) (push : Nat)
    (raw : List FieldLine) (recover : Bool) : Bool := by
  classical
  exact decide (Http3Spec.pushFieldsUsable (pushRules c) (Http3Spec.Fields.prepare raw recover) = true ∧
    (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
    ∀ bound, state.sentGoaway = some bound → push < bound)

/-- Installing a declared request retains raw identity and the receiver's
chosen preparation. A stream already present receives that same preparation. -/
noncomputable def promiseInstalled (c : Config) (state : Connection) (push : Nat)
    (raw : List FieldLine) (recover : Bool) : Connection :=
  let previous := (state.pushes push).getD { firstSeen := state.now }
  let usable := promiseUsable c state push raw recover
  let next := putPush state push { previous with
    fields := some raw, repaired := recover
    usable := usable, cancelled := previous.cancelled || !usable }
  let next := { next with pushCount := state.pushCount +
    if previous.fields = none ∧ previous.stream = none then 1 else 0 }
  match previous.stream with
  | none => next
  | some id => match next.streams id with
    | none => next
    | some row => putStream next id { row with requestFields := Http3Spec.Fields.prepare raw recover }

noncomputable def promiseRefusal (c : Config) (state : Connection) (push : Nat)
    (raw : List FieldLine) (recover : Bool) : Connection :=
  let next := promiseInstalled c state push raw recover
  match ((state.pushes push).getD { firstSeen := state.now }).stream with
  | none => emitControl next (.cancelPush push)
  | some id => cancelStream c next id .requestCancelled

noncomputable def promiseDelivery (c : Config) (state : Connection) (parent push : Nat)
    (raw : List FieldLine) (recover : Bool) : Connection :=
  emit (promiseInstalled c state push raw recover) []
    [.promised parent push (applicationFields (Http3Spec.Fields.prepare raw recover))]

theorem promiseFields_installs (c : Config) (state : Connection) (parent push : Nat)
    (raw : List FieldLine) (recover : Bool)
    (notDiscarded : ¬ (c.role = .client ∧ DiscardedPush state push))
    (matching : ¬ ∃ old, ((state.pushes push).getD { firstSeen := state.now }).fields = some old ∧
      protocolFields old ≠ protocolFields raw)
    (size : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw)
    (grammar : ReceivingRequestFields (Http3Spec.Fields.prepare raw recover) c.http.mandatoryAuthority) :
    promiseFields c state parent push raw recover =
      if promiseUsable c state push raw recover &&
          !((state.pushes push).getD { firstSeen := state.now }).cancelled then
        promiseDelivery c state parent push raw recover
      else promiseRefusal c state push raw recover := by
  classical
  have owner := (push_usable_shared c (Http3Spec.Fields.prepare raw recover) grammar).symm
  simp only [protocolFields] at matching
  simp only [promiseFields, prepare_fields_shared, notDiscarded, matching, size, grammar,
    not_true_eq_false, ite_false, owner, promiseUsable, promiseDelivery, promiseRefusal, promiseInstalled]
  rfl

/-- Every promise outcome carries its actual HTTP verdict and exact engine
effect. Successful retention is split by the real owner policy and cancellation
state; raw fields and the receiver's recovery choice are installed in both cases. -/
inductive PromiseRefines (c : Config) (state : Connection) (parent push : Nat)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (block : Bytes) (raw : List FieldLine) (recover : Bool) : Connection → Prop where
  | ignored (discarded : DiscardedPush state push)
      (permitted : (promiseVerdict connection message push block raw recover).must = [])
      (next : (promiseVerdict connection message push block raw recover).next.1 = connection) :
      PromiseRefines c state parent push connection message block raw recover state
  | duplicate (error : Http3Spec.Err.conn .generalProtocolError ∈
      (promiseVerdict connection message push block raw recover).may) :
      PromiseRefines c state parent push connection message block raw recover (connectionError state .general)
  | oversized (error : Http3Spec.msgErr ∈
      (promiseVerdict connection message push block raw recover).may) :
      PromiseRefines c state parent push connection message block raw recover (cancelStream c state parent .message)
  | malformed (error : Http3Spec.msgErr ∈
      (promiseVerdict connection message push block raw recover).must ++
      (promiseVerdict connection message push block raw recover).may) :
      PromiseRefines c state parent push connection message block raw recover (cancelStream c state parent .message)
  | delivered (permitted : (promiseVerdict connection message push block raw recover).must = [])
      (next : (promiseVerdict connection message push block raw recover).next.1 =
        promiseRecorded connection push raw recover)
      (usable : promiseUsable c state push raw recover = true)
      (active : ((state.pushes push).getD { firstSeen := state.now }).cancelled = false) :
      PromiseRefines c state parent push connection message block raw recover
        (promiseDelivery c state parent push raw recover)
  | refused (permitted : (promiseVerdict connection message push block raw recover).must = [])
      (next : (promiseVerdict connection message push block raw recover).next.1 =
        promiseRecorded connection push raw recover)
      (refused : promiseUsable c state push raw recover = false ∨
        ((state.pushes push).getD { firstSeen := state.now }).cancelled = true) :
      PromiseRefines c state parent push connection message block raw recover
        (promiseRefusal c state push raw recover)

set_option maxHeartbeats 1200000 in
theorem promiseFields_refines (c : Config) (state : Connection) (parent push : Nat)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (block : Bytes) (raw : List FieldLine) (recover : Bool)
    (view : PromiseView c state push connection) (client : c.role = .client)
    (bounded : VarInt push) (granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
    (notTunnel : message.tunnel = false) :
    PromiseRefines c state parent push connection message block raw recover
      (promiseFields c state parent push raw recover) := by
  classical
  have errors := promise_protocol_errors connection message push block raw recover bounded notTunnel
  dsimp only at errors
  have bound : Http3Spec.beyondMaxPushId connection.maxPushId push = false := by
    obtain ⟨maximum, present, limit⟩ := granted
    simp [view.maximum, present, Http3Spec.beyondMaxPushId, Nat.not_lt_of_ge limit]
  by_cases discarded : DiscardedPush state push
  · have ignored : (connection.role == .client && connection.discardedPushIds.contains push) = true := by
      simp [view.role, client, view.discarded.mpr discarded]
    rw [discarded_promise_ignored c state parent push raw recover client discarded]
    refine PromiseRefines.ignored discarded ?_ ?_
    · rw [errors.1, ignored, bound]
      rfl
    · rw [promise_protocol_connection connection message push block raw recover bounded, ignored]
      rfl
  · have notDiscarded : ¬ (c.role = .client ∧ DiscardedPush state push) := by tauto
    have ignored : (connection.role == .client && connection.discardedPushIds.contains push) = false := by
      simp [view.role, client, view.discarded, discarded]
    simp only [ignored, bound, Bool.false_eq_true, ite_false, Http3Spec.errIf, List.nil_append] at errors
    have next : (promiseVerdict connection message push block raw recover).next.1 =
        promiseRecorded connection push raw recover := by
      rw [promise_protocol_connection connection message push block raw recover bounded, ignored]
      rfl
    by_cases mismatch : ∃ old, ((state.pushes push).getD { firstSeen := state.now }).fields = some old ∧
        protocolFields old ≠ protocolFields raw
    · have actual : promiseFields c state parent push raw recover = connectionError state .general := by
        simp only [protocolFields] at mismatch
        simp [promiseFields, notDiscarded, mismatch]
      rw [actual]
      apply PromiseRefines.duplicate
      have duplicate := (promise_comparison _ _ push raw (view.history discarded)).mpr mismatch
      rw [errors.2.1]
      simp only [duplicate, ite_true, List.mem_append, List.mem_singleton]
      exact Or.inl (Or.inl trivial)
    · by_cases oversized : ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
          maximum < fieldSize raw
      · have actual : promiseFields c state parent push raw recover = cancelStream c state parent .message := by
          simp only [protocolFields] at mismatch
          simp [promiseFields, notDiscarded, mismatch, oversized]
        rw [actual]
        apply PromiseRefines.oversized
        obtain ⟨maximum, present, large⟩ := oversized
        rw [errors.2.1]
        simp [view.limit, present, large]
      · by_cases grammar : ReceivingRequestFields (Http3Spec.Fields.prepare raw recover) c.http.mandatoryAuthority
        · have permitted : (promiseVerdict connection message push block raw recover).must = [] := by
            have request := request_header_configured_errors { kind := .request, isLocal := false }
              (Http3Spec.Fields.prepare raw recover) false c.http.mandatoryAuthority grammar
            rw [errors.1]
            simpa [view.schemes, initialMessageMeaning, values] using request
          rw [promiseFields_installs c state parent push raw recover notDiscarded mismatch oversized grammar]
          cases usable : promiseUsable c state push raw recover with
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ite_false]
            exact PromiseRefines.refused permitted next (Or.inl usable)
          | true =>
            cases active : ((state.pushes push).getD { firstSeen := state.now }).cancelled with
            | false =>
              simp only [Bool.not_false, Bool.and_self, ite_true]
              exact PromiseRefines.delivered permitted next usable active
            | true =>
              simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
              exact PromiseRefines.refused permitted next (Or.inr active)
        · have actual : promiseFields c state parent push raw recover = cancelStream c state parent .message := by
            simp only [protocolFields] at mismatch
            simp [promiseFields, prepare_fields_shared, notDiscarded, mismatch, oversized, grammar]
          rw [actual]
          apply PromiseRefines.malformed
          have bad := promise_grammar_error (Http3Spec.Fields.prepare raw recover) c.http.mandatoryAuthority grammar
          rw [errors.1, errors.2.1]
          simp only [view.schemes, List.mem_append] at bad ⊢
          tauto

#print axioms promiseFields_installs
#print axioms promiseFields_refines

end Http3Engine.Refinement

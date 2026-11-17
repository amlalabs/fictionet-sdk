import Http3EngineSpec.PromiseSnapshot
import Http3EngineSpec.PushSendingRefinement
import Http3EngineSpec.AutomaticMessages

namespace Http3Engine.Refinement

/-- The sending permission's view of current live promises and negotiated
limits. Historical retirement is handled by the temporal connection relation. -/
noncomputable def promiseSendSnapshot (c : Config) (state : Connection) : Http3Spec.SendState := by
  classical
  exact {
    role := c.role
    controlOpened := state.localControl.isSome
    schemes := { label := "configured", mandatoryAuthority := fun scheme => decide (c.http.mandatoryAuthority scheme) }
    pushRules := pushRules c
    maxPushId := state.peerMaximumPush
    peerGoaway := state.peerGoaway
    promised := livePromises state }

theorem canPromise_protocol {c : Config} {state : Connection} {parent push : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : CanPromise c state parent push fields sec overrideLimit) :
    Http3Spec.CanSendDecodedPushPromise (promiseSendSnapshot c state) push fields := by
  obtain ⟨server, _, _, continuing, _, _, maximum, pushable, matching, _, _, _, _, _⟩ := accepted
  refine ⟨server, ?_, ?_, ?_, request_fields_protocol pushable.1,
    request_fields_optional pushable.1, pushed_sender_policy pushable⟩
  · obtain ⟨limit, present, bound⟩ := maximum
    simp [promiseSendSnapshot, present, Http3Spec.beyondMaxPushId, Nat.not_lt_of_ge bound]
  · intro old member
    obtain ⟨previous, raw, found, retained, pairs⟩ := live_promises_member member
    have same := (matching previous found).2 raw retained
    exact pairs.symm.trans same
  · simp [promiseSendSnapshot, continuing]

/-- Local PUSH_PROMISE admission simultaneously satisfies HTTP/3's
connection permission and the shared bodyless HTTP request contract. -/
theorem promise_sending_refines {c : Config} {state : Connection} {parent push : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : CanPromise c state parent push fields sec overrideLimit) :
    Http3Spec.SendTransition (promiseSendSnapshot c state) (.decodedPromise push fields)
      ((promiseSendSnapshot c state).afterFrame (.pushPromise push []) (Http3Spec.Fields.pairs fields)) ∧
    HttpSemantics.SentMessageValid .http3 (sendContext c fields none)
      (.request (Http3Spec.semanticsBytes ((values fields ":method").headD []))) none
      ⟨Http3Spec.Fields.projectFields fields, [], []⟩ :=
  ⟨⟨canPromise_protocol accepted, rfl⟩, promised_message_valid accepted⟩

#print axioms canPromise_protocol
#print axioms promise_sending_refines

end Http3Engine.Refinement

import Http3EngineSpec.DecodedHeadersRefinement
import Http3EngineSpec.PromiseSnapshot

namespace Http3Engine.Refinement

/-- QPACK acknowledgments do not change the HTTP promise history or policy. -/
theorem promise_view_acknowledged {c : Config} {state : Connection} {push : Nat}
    {connection : Http3Spec.ConnState} (view : PromiseView c state push connection)
    (id : Nat) (sec : Section) :
    PromiseView c (acknowledgedSection state id sec) push connection := by
  unfold acknowledgedSection
  split
  · exact view
  · exact ⟨view.role, view.maximum, view.limit, view.schemes, view.policy,
      view.discarded, view.history⟩

inductive DecodedPromiseRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id push : Nat) (row : Stream) (sec : Section) (body block : Bytes)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (excess recover : Bool) : Connection → Prop where
  | decompression
      (error : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.error Qpack.dfConnection)) :
      DecodedPromiseRefines limits c state id push row sec body block connection message excess recover
        (connectionError state .decompression)
  | oversized
      (certificate : BodyRefines limits state.qpack.decoding sec body
        (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id) .oversized) :
      DecodedPromiseRefines limits c state id push row sec body block connection message excess recover
        (oversizedHeaders c state id row)
  | promise (fields : List FieldLine) (references : List Nat)
      (decoded : Qpack.decodeLines limits (tableView state.qpack.decoding) sec.required sec.base
        body (Qpack.isRequestStream id) = .ok (fields, requiredCount references))
      (allowed : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.decoded sec.required fields))
      (meaning : PromiseRefines c (acknowledgedSection state id sec) id push
        connection message block fields recover next) :
      DecodedPromiseRefines limits c state id push row sec body block connection message excess recover next

/-- Complete PUSH_PROMISE decoding joins the actual QPACK body and all HTTP
promise outcomes, including duplicate comparison and owner-policy refusal. -/
theorem decoded_promise_refines {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id push : Nat) (row : Stream) (sec : Section)
    (limits : Qpack.Limits) (body block : Bytes) (excess recover : Bool)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
    (view : PromiseView c state push connection) (client : c.role = .client)
    (bounded : VarInt push)
    (granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
    (notTunnel : message.tunnel = false) :
    DecodedPromiseRefines limits c state id push row sec body block connection message excess recover
      (decodeFrameSection c state id row (.pushPromise push sec) sec excess recover) := by
  have static : c.staticTable = normativeStaticTable := configuration.2.1
  have correct := decode_body_refines (table := state.qpack.decoding) parsed
    (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id)
  rw [← static] at correct
  unfold decodeFrameSection
  cases decoded : decodeWithMaximum c.staticTable state.qpack.decoding sec
      (settingsValues c.localSettings).fields with
  | invalid =>
    rw [decoded] at correct
    exact DecodedPromiseRefines.decompression correct
  | oversized =>
    rw [decoded] at correct
    exact DecodedPromiseRefines.oversized correct
  | complete fields references =>
    rw [decoded] at correct
    by_cases reject : excess = true ∧ requiredCount references < sec.required
    · simp only [reject]
      apply DecodedPromiseRefines.decompression
      simpa only [reject, and_self, ite_true] using correct.2
    · simp only [reject, ite_false]
      apply DecodedPromiseRefines.promise fields references correct.1
      · simpa only [BodyRefines, reject, ite_false] using correct.2
      · apply promiseFields_refines c (acknowledgedSection state id sec) id push
          connection message block fields recover (promise_view_acknowledged view id sec)
          client bounded _ notTunnel
        unfold acknowledgedSection
        split <;> exact granted

theorem run_decoded_promise_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id push : Nat) (row : Stream) (sec : Section) (limits : Qpack.Limits)
    (body block : Bytes) (excess recover : Bool) (message : Http3Spec.MsgState)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
    (client : c.role = .client) (bounded : VarInt push)
    (granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
    (notTunnel : message.tunnel = false) :
    DecodedPromiseRefines limits c state id push row sec body block (promiseSnapshot c state)
      message excess recover
      (decodeFrameSection c state id row (.pushPromise push sec) sec excess recover) :=
  decoded_promise_refines configuration state id push row sec limits body block excess recover
    (promiseSnapshot c state) message parsed
    (promise_snapshot_view ((initial_encoding_state c negotiated).run configuration execution) push)
    client bounded granted notTunnel

#print axioms promise_view_acknowledged
#print axioms decoded_promise_refines
#print axioms run_decoded_promise_refines

end Http3Engine.Refinement

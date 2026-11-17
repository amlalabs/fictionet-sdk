import Http3EngineSpec.ReceivingInitialRefinement
import Http3EngineSpec.ReceivingRun

namespace Http3Engine.Refinement

noncomputable def receivingMessageKind (c : Config) (row : Stream) : Http3Spec.MsgKind := by
  classical
  exact if ReceivingResponse c row then responseMessageKind row else .request

def trailerHeaderRow (row : Stream) : Stream :=
  { row with receiving := { row.receiving with phase := .trailers } }

/-- Initial headers use their method/status-sensitive declaration rules;
later headers either complete trailers or select a protocol message/sequence error. -/
inductive HeadersRefine (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (fields : List FieldLine) (size : Nat) : Connection → Prop where
  | initial
      (phase : row.receiving.phase = .initial)
      (joined : InitialHeadersRefine c state id row interim fields next) :
      HeadersRefine c state id row interim fields size next
  | sequence
      (error : Http3Spec.Err.conn .frameUnexpected ∈
        (Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
          Http3Spec.FrameType.headers size (protocolFields fields)).1) :
      HeadersRefine c state id row interim fields size (connectionError state .frameUnexpected)
  | malformed
      (error : Http3Spec.msgErr ∈
        (Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
          Http3Spec.FrameType.headers size (protocolFields fields)).1 ++
        (Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
          Http3Spec.FrameType.headers size (protocolFields fields)).2.1) :
      HeadersRefine c state id row interim fields size (cancelStream c state id .message)
  | trailers
      (phase : row.receiving.phase = .body)
      (allowed : (Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
        Http3Spec.FrameType.headers size (protocolFields fields)).1 = [])
      (next : (Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
        Http3Spec.FrameType.headers size (protocolFields fields)).2.2 =
          receivingMeaning (trailerHeaderRow row) interim) :
      HeadersRefine c state id row interim fields size
        (emit (putStream state id (trailerHeaderRow row)) [] [.trailers id (applicationFields fields)])

theorem messageHeaders_refines (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair interim : Bool) (size : Nat)
    (declaration : ReceivedDeclaration row)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw) :
    HeadersRefine c state id row interim
      (if repair then repairFields (normalize raw) else normalize raw) size
      (messageHeaders c state id row raw repair) := by
  classical
  by_cases tunnel : row.tunnel = true
  · have actual : messageHeaders c state id row raw repair = connectionError state .frameUnexpected := by
      simp [messageHeaders, within, tunnel]
    rw [actual]
    apply HeadersRefine.sequence
    simp [Http3Spec.msgFrame, receivingMeaning, tunnel, Http3Spec.FrameType.headers,
      Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType]
  · have notTunnel : row.tunnel = false := Bool.eq_false_iff.mpr tunnel
    by_cases initial : row.receiving.phase = .initial
    · exact HeadersRefine.initial initial
        (messageHeaders_initial_refines c state id row raw repair interim initial notTunnel within)
    · by_cases body : row.receiving.phase = .body
      · let fields := if repair then repairFields (normalize raw) else normalize raw
        let protocol := Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
          Http3Spec.FrameType.headers size (protocolFields fields)
        obtain ⟨next, actual⟩ := messageHeaders_body_protocol c state id row interim
          (receivingMessageKind c row) raw repair size declaration body notTunnel within
        by_cases accepted : protocol.1 = [] ∧ protocol.2.1 = []
        · rw [ite_eq_left accepted] at actual
          rw [actual]
          exact HeadersRefine.trailers body accepted.1 next
        · rw [ite_eq_right accepted] at actual
          rw [actual]
          apply HeadersRefine.malformed
          apply trailer_error_protocol row interim (receivingMessageKind c row) fields
            (decide (ReceivingResponse c row)) size declaration body notTunnel
          intro checked
          exact accepted ((trailer_admission_protocol row interim (receivingMessageKind c row)
            fields (decide (ReceivingResponse c row)) size declaration body notTunnel).mp checked)
      · have actual : messageHeaders c state id row raw repair = connectionError state .frameUnexpected := by
          cases phase : row.receiving.phase <;> simp_all [messageHeaders]
        rw [actual]
        apply HeadersRefine.sequence
        cases phase : row.receiving.phase <;>
          simp_all [Http3Spec.msgFrame, receivingMeaning, Http3Spec.FrameType.headers,
            Http3Spec.FrameType.data]

theorem run_messageHeaders_refines {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (raw : List FieldLine) (repair interim : Bool) (size : Nat)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw) :
    HeadersRefine c state id row interim
      (if repair then repairFields (normalize raw) else normalize raw) size
      (messageHeaders c state id row raw repair) :=
  messageHeaders_refines c state id row raw repair interim size
    (run_received_declaration execution id row found) within

#print axioms messageHeaders_refines
#print axioms run_messageHeaders_refines

end Http3Engine.Refinement

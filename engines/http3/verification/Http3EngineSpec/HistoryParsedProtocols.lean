import Http3EngineSpec.HistoryDecodedProtocols
import Http3EngineSpec.HistoryPlacement
import Http3EngineSpec.ParsedFieldProtocolRefinement

namespace Http3Engine.Refinement

open Classical

/-- An already admitted field frame is interpreted with the saved prefix.
`body` is its actual representation input at completion, or the separately
proved representation witness on internal resumption. It is not asserted to
be the original whole field-section payload. -/
inductive ParsedFieldProtocolAt (limits : Qpack.Limits) (body : Bytes) (c : Config)
    (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (row : Stream) (excess recover interim : Bool) :
    Frame → Connection → Prop where
  | headers (sec : Section)
      (meaning : DecodedHeadersProtocolAt limits c state history id row sec body body
        excess recover interim next) :
      ParsedFieldProtocolAt limits body c state history id row excess recover interim (.headers sec) next
  | promiseError (push : Nat) (sec : Section) (error : Error) (code : Http3Spec.H3Error)
      (same : error = Error.ofHttpError code)
      (allowed : Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim))
        (.decodedFrame (promiseWire push body) [] recover)) (.connError code)) :
      ParsedFieldProtocolAt limits body c state history id row excess recover interim (.pushPromise push sec)
        (connectionError state error)
  | promise (push : Nat) (sec : Section)
      (meaning : DecodedPromiseProtocolRefines limits c state id push row sec body
        { promiseSnapshot c state with receivedPushes := history } (receivingMeaning row interim) (promiseWire push body) excess recover next) :
      ParsedFieldProtocolAt limits body c state history id row excess recover interim (.pushPromise push sec) next

theorem MessageCertificates.promisePlacementAt {c : Config} {state : Connection} {id : Nat} {row : Stream}
    (facts : MessageCertificates c state id row) (history : List Http3Spec.PushReception) (push : Nat) (sec : Section) (body : Bytes)
    (bounded : VarInt push) (error : Error)
    (misplaced : placementError c state row (.pushPromise push sec) = some error)
    (interim recover : Bool) :
    ∃ code, error = Error.ofHttpError code ∧
      Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim))
        (.decodedFrame (promiseWire push body) [] recover)) (.connError code) := by
  apply facts.placement_with_history history (interim := interim) (recover := recover)
  have payload := congrArg Http3Spec.PayloadCheck.frame (promise_wire_parse push body bounded)
  obtain ⟨code, same, _⟩ := promise_payload_placement_refines c state row (promiseWire push body)
    push body sec error [] false false .response facts.message payload misplaced
  refine ⟨code, same, ?_⟩
  intro fields interim recover make
  obtain ⟨other, equal, permitted⟩ := promise_payload_placement_refines c state row (promiseWire push body)
    push body sec error fields interim recover make facts.message payload misplaced
  have codes : code = other := by
    have numeric := congrArg Error.code (same.symm.trans equal)
    rw [http_error_code, http_error_code] at numeric
    cases code <;> cases other <;> simp_all [Http3Spec.H3Error.code]
  simpa only [codes] using permitted

theorem parsed_field_protocol_with_history {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id : Nat) (row : Stream) (frame : Frame)
    (duplicates excess recover interim : Bool) (facts : MessageCertificates c state id row)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    (field : PendingField frame) (limits : Qpack.Limits) (body : Bytes)
    (parsed : ∀ sec, frame.sec = some sec → Qpack.Interface.readReps limits body = .ok sec.lines) :
    ParsedFieldProtocolAt limits body c state history id row excess recover interim frame
      (processFrame c state id row frame duplicates excess recover) := by
  have message := facts.message
  cases frame <;> simp only [PendingField] at field
  case headers sec =>
    have dispatch : processFrame c state id row (.headers sec) duplicates excess recover =
        decodeFrameSection c state id row (.headers sec) sec excess recover := by
      rcases message with request | ⟨push, pushed⟩ <;> simp [processFrame, *]
    rw [dispatch]
    apply ParsedFieldProtocolAt.headers sec
    apply decoded_headers_restore_history historyValid facts (facts.encoding.streams id row facts.found)
    exact decoded_headers_protocol_refines configuration state id row sec limits body body excess recover interim
      (parsed sec rfl) facts.responses facts.found (facts.received id row facts.found)
      facts.live facts.message (facts.method interim) (facts.rejection interim)
  case pushPromise push sec =>
    have dispatch : processFrame c state id row (.pushPromise push sec) duplicates excess recover =
        if c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel then connectionError state .frameUnexpected
        else if ¬ VarInt push ∨ ¬ (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum) then
          connectionError state .id
        else decodeFrameSection c state id row (.pushPromise push sec) sec excess recover := by
      rcases message with request | ⟨p, pushed⟩ <;> simp [processFrame, *]
    rw [dispatch]
    by_cases wrong : c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel = true
    · rw [ite_eq_left wrong]
      have placement : placementError c state row (.pushPromise push sec) = some .frameUnexpected := by
        rw [promise_placement_shape c state row push sec message, ite_eq_left wrong]
      obtain ⟨code, same, allowed⟩ := facts.promisePlacementAt history push sec body field .frameUnexpected placement interim recover
      exact .promiseError push sec .frameUnexpected code same allowed
    · rw [ite_eq_right wrong]
      by_cases invalid : ¬ VarInt push ∨ ¬ (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
      · rw [ite_eq_left invalid]
        have placement : placementError c state row (.pushPromise push sec) = some .id := by
          rw [promise_placement_shape c state row push sec message, ite_eq_right wrong, ite_eq_left invalid]
        obtain ⟨code, same, allowed⟩ := facts.promisePlacementAt history push sec body field .id placement interim recover
        exact .promiseError push sec .id code same allowed
      · rw [ite_eq_right invalid]
        have client : c.role = .client := by tauto
        have granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum := by tauto
        have notTunnel : row.tunnel = false := by cases tunnel : row.tunnel <;> simp_all
        apply ParsedFieldProtocolAt.promise push sec
        apply decoded_promise_restore_history historyValid client field (promise_wire_parse push body field) notTunnel
        exact decoded_promise_protocol_refines configuration state id push row sec limits body body excess recover
          (promiseSnapshot c state) (receivingMeaning row interim) (promiseWire push body) (parsed sec rfl)
          (promise_wire_parse push body field) facts.encoding facts.responses facts.received facts.context
          facts.declarations (facts.encoding.streams id row facts.found)
          (promise_snapshot_view facts.encoding push) client field granted notTunnel rfl

#print axioms MessageCertificates.promisePlacementAt
#print axioms parsed_field_protocol_with_history

end Http3Engine.Refinement

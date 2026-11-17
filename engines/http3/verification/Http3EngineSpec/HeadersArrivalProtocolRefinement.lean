import Http3EngineSpec.DecodedHeadersProtocolRefinement
import Http3EngineSpec.PushHeadersArrivalRefinement

namespace Http3Engine.Refinement

open Classical

inductive HeadersArrivalProtocolRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (sec : Section)
    (excess recover interim : Bool) : Connection → Prop where
  | placement
      (error : Http3Spec.Err.conn .frameUnexpected ∈
        (Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
          raw.type raw.payload.length []).1) :
      HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim
        (connectionError state .frameUnexpected)
  | prefix (bytes : Bytes)
      (payload : FieldPayload raw (.headers sec) bytes)
      (error : Qpack.SectionOutcomeAllowed limits ⟨excess⟩ (sectionContext c state) id bytes
        (.error Qpack.dfConnection)) :
      HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim
        (connectionError state .decompression)
  | oversized (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (permission : Http3Spec.msgErr ∈
        Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits rest) :
      HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim
        (oversizedHeaders c state id row)
  | waiting (bytes rest : Bytes)
      (payload : FieldPayload raw (.headers sec) bytes)
      (protocol : Qpack.decodeSection limits ⟨excess⟩ (sectionContext c state) id bytes =
        if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.headers sec)] })) then
          .error Qpack.dfConnection else .blocked ⟨id, sec.required, sec.base, rest⟩) :
      HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim
        (if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.headers sec)] })) then
          connectionError (putStream state id { row with pending := [.frame (.headers sec)] }) .decompression
         else putStream state id { row with pending := [.frame (.headers sec)] })
  | interpreted (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (protocol : BoundedSectionRefines limits ⟨excess⟩ (sectionContext c state) id bytes sec
        (settingsValues c.localSettings).fields
        (decodeWithMaximum normativeStaticTable state.qpack.decoding sec (settingsValues c.localSettings).fields))
      (message : DecodedHeadersProtocolRefines limits c state id row sec rest raw.payload
        excess recover interim next) :
      HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim next

theorem ready_headers_dispatch (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (sec : Section) (duplicates excess recover : Bool)
    (found : state.streams id = some row) (reading : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (authorized : PushReady state row) (empty : row.pending = [])
    (placed : placementError c state row (.headers sec) = none) :
    receiveFrame c state id (.headers sec) duplicates excess recover =
      if ¬ PrefixValid (settingsValues c.localSettings).table state.qpack.decoding.insertCount sec then
        connectionError state .decompression
      else if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize then
        oversizedHeaders c state id row
      else if state.qpack.decoding.insertCount < sec.required then
        if BlockedLimitExceeded (settingsValues c.localSettings).blocked
            (Blocked (putStream state id { row with pending := [.frame (.headers sec)] })) then
          connectionError (putStream state id { row with pending := [.frame (.headers sec)] }) .decompression
        else putStream state id { row with pending := [.frame (.headers sec)] }
      else decodeFrameSection c state id row (.headers sec) sec excess recover := by
  rcases message with request | ⟨push, pushed⟩
  · exact request_headers_dispatch c state id row sec duplicates excess recover found reading request empty placed
  · exact ready_push_headers_dispatch c state id push row sec duplicates excess recover found reading pushed
      authorized empty placed

/-- A ready request or push HEADERS arrival carries the actual complete
field-section octets. Normal HTTP interpretation now reaches the complete
protocol verdict; prefix errors, blocked sections, and resource refusal retain
their independent QPACK or field-prefix certificates. -/
theorem run_ready_headers_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (sec : Section)
    (duplicates excess recover interim : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (authorized : PushReady state row) (empty : row.pending = [])
    (parsed : decodePeerFrame limits c state row raw = .ok (.headers sec)) :
    HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim
      (receiveFrame c state id (.headers sec) duplicates excess recover) := by
  have rawType := decoded_frame_type limits c state row raw (.headers sec) parsed
  by_cases placed : placementError c state row (.headers sec) = none
  · obtain ⟨bytes, pfx, lines, payload, read, same⟩ :=
      decoded_section_source limits c state row raw (.headers sec) sec message reading placed parsed rfl
    obtain ⟨rest, head, body⟩ := parsed_section_parts read
    have linesEqual : sec.lines = lines := by rw [same]; rfl
    rw [← linesEqual] at body
    rw [ready_headers_dispatch c state id row sec duplicates excess recover found reading message authorized empty placed]
    by_cases valid : PrefixValid (settingsValues c.localSettings).table state.qpack.decoding.insertCount sec
    · rw [ite_eq_right (not_not.mpr valid)]
      have countValid : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
          state.qpack.decoding.insertCount pfx.encodedRequired = some sec.required := by
        simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.1
      have baseValid : Qpack.decodeBase sec.required pfx.sign pfx.delta = some sec.base := by
        simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.2
      by_cases large : ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize
      · rw [ite_eq_left large]
        apply HeadersArrivalProtocolRefines.oversized bytes rest pfx payload head
        obtain ⟨maximum, advertised, exceeded⟩ := large
        have exceeding : maximum < Http3Spec.fieldPrefixMinimum sec.lines := exceeded
        simp [Http3Spec.fieldPrefixErrors, advertised, body, Http3Spec.errIf, exceeding]
      · rw [ite_eq_right large]
        by_cases waiting : state.qpack.decoding.insertCount < sec.required
        · rw [ite_eq_left waiting]
          apply HeadersArrivalProtocolRefines.waiting bytes rest payload
          exact blocked_section_outcome ((initial_encoding_state c negotiated).run configuration execution)
            found empty head rfl countValid baseValid waiting ⟨excess⟩
        · rw [ite_eq_right waiting]
          apply HeadersArrivalProtocolRefines.interpreted bytes rest pfx payload head
          · exact bounded_section_refines head body c state id (settingsValues c.localSettings).fields excess
              countValid baseValid (Nat.le_of_not_lt waiting) (empty_not_held found empty)
          · exact run_decoded_headers_protocol_refines configuration execution id row found reading message
              sec limits rest raw.payload excess recover interim body
    · rw [ite_eq_left valid]
      apply HeadersArrivalProtocolRefines.prefix bytes payload
      apply arrived_prefix_failure head ⟨excess⟩ (sectionContext c state) id lines
      simpa only [sectionContext, tableView, ← same] using valid
  · have error : placementError c state row (.headers sec) = some .frameUnexpected := by
      rcases message with request | ⟨push, pushed⟩ <;>
        simp only [placementError, *] at placed ⊢ <;> split <;> simp_all
    have actual : receiveFrame c state id (.headers sec) duplicates excess recover =
        connectionError state .frameUnexpected := by
      rcases message with request | ⟨push, pushed⟩ <;>
        simp [receiveFrame, *]
    rw [actual]
    apply HeadersArrivalProtocolRefines.placement
    have phase : row.tunnel = true ∨ row.receiving.phase = .trailers ∨
        row.receiving.phase = .finished ∨ row.receiving.phase = .abandoned := by
      rcases message with request | ⟨push, pushed⟩ <;>
        cases tunnel : row.tunnel <;> simp_all [placementError] <;> tauto
    rw [← rawType]
    rcases phase with tunnel | trailers | finished | abandoned <;>
      simp [frameType, Http3Spec.msgFrame, receivingMeaning, *, Http3Spec.FrameType.headers,
        Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType]

theorem run_request_headers_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (sec : Section)
    (duplicates excess recover interim : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (request : row.kind = .request) (empty : row.pending = [])
    (parsed : decodePeerFrame limits c state row raw = .ok (.headers sec)) :
    HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim
      (receiveFrame c state id (.headers sec) duplicates excess recover) :=
  run_ready_headers_protocol_refines configuration execution id row raw limits sec duplicates excess recover interim
    found reading (Or.inl request) (by simp [PushReady, request]) empty parsed

theorem run_ready_push_headers_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (sec : Section)
    (duplicates excess recover interim : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (pushed : row.kind = .push push)
    (authorized : PushReady state row) (empty : row.pending = [])
    (parsed : decodePeerFrame limits c state row raw = .ok (.headers sec)) :
    HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim
      (receiveFrame c state id (.headers sec) duplicates excess recover) :=
  run_ready_headers_protocol_refines configuration execution id row raw limits sec duplicates excess recover interim
    found reading (Or.inr ⟨push, pushed⟩) authorized empty parsed

#print axioms run_ready_headers_protocol_refines
#print axioms run_request_headers_protocol_refines
#print axioms run_ready_push_headers_protocol_refines

end Http3Engine.Refinement

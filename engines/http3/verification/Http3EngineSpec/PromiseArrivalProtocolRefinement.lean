import Http3EngineSpec.PromiseArrivalRefinement
import Http3EngineSpec.DecodedPromiseProtocolRefinement

namespace Http3Engine.Refinement

open Classical

inductive PromiseArrivalProtocolRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (sec : Section)
    (excess recover : Bool) : Connection → Prop where
  | prefix (bytes : Bytes)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (error : Qpack.SectionOutcomeAllowed limits ⟨excess⟩ (sectionContext c state) id bytes
        (.error Qpack.dfConnection)) :
      PromiseArrivalProtocolRefines limits c state id push row raw sec excess recover
        (connectionError state .decompression)
  | oversized (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (permission : Http3Spec.msgErr ∈
        Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits rest) :
      PromiseArrivalProtocolRefines limits c state id push row raw sec excess recover
        (oversizedHeaders c state id row)
  | waiting (bytes rest : Bytes)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (protocol : Qpack.decodeSection limits ⟨excess⟩ (sectionContext c state) id bytes =
        if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.pushPromise push sec)] })) then
          .error Qpack.dfConnection else .blocked ⟨id, sec.required, sec.base, rest⟩) :
      PromiseArrivalProtocolRefines limits c state id push row raw sec excess recover
        (if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.pushPromise push sec)] })) then
          connectionError (putStream state id { row with pending := [.frame (.pushPromise push sec)] }) .decompression
         else putStream state id { row with pending := [.frame (.pushPromise push sec)] })
  | interpreted (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (protocol : BoundedSectionRefines limits ⟨excess⟩ (sectionContext c state) id bytes sec
        (settingsValues c.localSettings).fields
        (decodeWithMaximum normativeStaticTable state.qpack.decoding sec (settingsValues c.localSettings).fields))
      (message : DecodedPromiseProtocolRefines limits c state id push row sec rest
        (promiseSnapshot c state) (receivingMeaning row) raw excess recover next) :
      PromiseArrivalProtocolRefines limits c state id push row raw sec excess recover next

/-- Every placed PUSH_PROMISE branch uses the original payload and the
actual QPACK block it contains. A complete interpretation includes the full
HTTP step and the concrete promise installation, delivery or refusal effect. -/
theorem run_placed_promise_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (sec : Section)
    (duplicates excess recover : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (request : row.kind = .request)
    (empty : row.pending = [])
    (placed : placementError c state row (.pushPromise push sec) = none)
    (parsed : decodePeerFrame limits c state row raw = .ok (.pushPromise push sec)) :
    PromiseArrivalProtocolRefines limits c state id push row raw sec excess recover
      (receiveFrame c state id (.pushPromise push sec) duplicates excess recover) := by
  have encoding := (initial_encoding_state c negotiated).run configuration execution
  have placement : c.role = .client ∧ row.tunnel = false ∧ VarInt push ∧
      (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum) := by
    simp only [placementError, request] at placed
    split_ifs at placed; simp_all
  rcases placement with ⟨client, notTunnel, bounded, granted⟩
  obtain ⟨bytes, pfx, lines, payload, read, same⟩ :=
    decoded_section_source limits c state row raw (.pushPromise push sec) sec (Or.inl request) reading placed parsed rfl
  obtain ⟨rest, head, body⟩ := parsed_section_parts read
  have linesEqual : sec.lines = lines := by rw [same]; rfl
  rw [← linesEqual] at body
  rw [request_promise_dispatch c state id push row sec duplicates excess recover found reading request empty client notTunnel bounded granted placed]
  by_cases valid : PrefixValid (settingsValues c.localSettings).table state.qpack.decoding.insertCount sec
  · rw [ite_eq_right (not_not.mpr valid)]
    have countValid : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount pfx.encodedRequired = some sec.required := by
      simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.1
    have baseValid : Qpack.decodeBase sec.required pfx.sign pfx.delta = some sec.base := by
      simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.2
    by_cases large : ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize
    · rw [ite_eq_left large]
      apply PromiseArrivalProtocolRefines.oversized bytes rest pfx payload head
      obtain ⟨maximum, advertised, exceeded⟩ := large
      have exceeding : maximum < Http3Spec.fieldPrefixMinimum sec.lines := exceeded
      simp [Http3Spec.fieldPrefixErrors, advertised, body, Http3Spec.errIf, exceeding]
    · rw [ite_eq_right large]
      by_cases waiting : state.qpack.decoding.insertCount < sec.required
      · rw [ite_eq_left waiting]
        apply PromiseArrivalProtocolRefines.waiting bytes rest payload
        exact blocked_section_outcome encoding found empty head rfl countValid baseValid waiting ⟨excess⟩
      · rw [ite_eq_right waiting]
        apply PromiseArrivalProtocolRefines.interpreted bytes rest pfx payload head
        · exact bounded_section_refines head body c state id (settingsValues c.localSettings).fields excess
            countValid baseValid (Nat.le_of_not_lt waiting) (empty_not_held found empty)
        · exact decoded_promise_protocol_refines configuration state id push row sec limits rest bytes excess recover
            (promiseSnapshot c state) (receivingMeaning row) raw body (promise_payload_clean payload).1
            encoding (run_checked_receiving execution) (run_received_declaration execution)
            (run_push_context execution) (run_push_declarations execution) (encoding.streams id row found)
            (promise_snapshot_view encoding push) client bounded granted notTunnel rfl
  · rw [ite_eq_left valid]
    apply PromiseArrivalProtocolRefines.prefix bytes payload
    apply arrived_prefix_failure head ⟨excess⟩ (sectionContext c state) id lines
    simpa only [sectionContext, tableView, ← same] using valid

#print axioms run_placed_promise_protocol_refines

end Http3Engine.Refinement

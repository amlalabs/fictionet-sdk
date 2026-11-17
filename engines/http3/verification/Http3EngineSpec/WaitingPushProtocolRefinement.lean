import Http3EngineSpec.WaitingPushRefinement

namespace Http3Engine.Refinement

open Classical

/-- An unknown promise permits buffering, not delivery of an invented
response meaning. Only actual prefix/resource failures can precede waiting. -/
inductive WaitingPushProtocolRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (sec : Section)
    (excess : Bool) : Connection → Prop where
  | prefix (bytes : Bytes) (payload : FieldPayload raw (.headers sec) bytes)
      (error : Qpack.SectionOutcomeAllowed limits ⟨excess⟩ (sectionContext c state) id bytes
        (.error Qpack.dfConnection)) :
      WaitingPushProtocolRefines limits c state id push row raw sec excess (connectionError state .decompression)
  | oversized (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (permission : Http3Spec.msgErr ∈ Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits rest) :
      WaitingPushProtocolRefines limits c state id push row raw sec excess (oversizedHeaders c state id row)
  | limit (required : Qpack.BlockedLimitError
      (sectionContext c (putStream state id { row with pending := [.frame (.headers sec)] })) Qpack.dfConnection) :
      WaitingPushProtocolRefines limits c state id push row raw sec excess
        (connectionError (putStream state id { row with pending := [.frame (.headers sec)] }) .decompression)
  | buffered (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (body : Qpack.Interface.readReps limits rest = .ok sec.lines)
      (count : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount pfx.encodedRequired = some sec.required)
      (base : Qpack.decodeBase sec.required pfx.sign pfx.delta = some sec.base)
      (allowed : Http3Spec.BufferPushHeaders (promiseSnapshot c state) push raw [] [⟨push, raw⟩])
      (within : ¬ Qpack.BlockedLimitError
        (sectionContext c (putStream state id { row with pending := [.frame (.headers sec)] })) Qpack.dfConnection) :
      WaitingPushProtocolRefines limits c state id push row raw sec excess
        (putStream state id { row with pending := [.frame (.headers sec)] })

theorem run_waiting_push_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (sec : Section)
    (duplicates excess recover : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (pushed : row.kind = .push push) (waiting : ¬ PushReady state row)
    (empty : row.pending = []) (placed : placementError c state row (.headers sec) = none)
    (parsed : decodePeerFrame limits c state row raw = .ok (.headers sec)) :
    WaitingPushProtocolRefines limits c state id push row raw sec excess
      (receiveFrame c state id (.headers sec) duplicates excess recover) := by
  have encoding := (initial_encoding_state c negotiated).run configuration execution
  have rawType := decoded_frame_type limits c state row raw (.headers sec) parsed
  obtain ⟨bytes, pfx, lines, payload, read, same⟩ :=
    decoded_section_source limits c state row raw (.headers sec) sec (Or.inr ⟨push, pushed⟩) reading placed parsed rfl
  obtain ⟨rest, head, body⟩ := parsed_section_parts read
  have linesEqual : sec.lines = lines := by rw [same]; rfl
  rw [← linesEqual] at body
  rw [waiting_push_headers_dispatch c state id push row sec duplicates excess recover found reading pushed waiting empty placed]
  by_cases valid : PrefixValid (settingsValues c.localSettings).table state.qpack.decoding.insertCount sec
  · rw [ite_eq_right (not_not.mpr valid)]
    have countValid : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount pfx.encodedRequired = some sec.required := by
      simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.1
    have baseValid : Qpack.decodeBase sec.required pfx.sign pfx.delta = some sec.base := by
      simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.2
    by_cases large : ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize
    · rw [ite_eq_left large]
      apply WaitingPushProtocolRefines.oversized bytes rest pfx payload head
      obtain ⟨maximum, advertised, exceeded⟩ := large
      have exceeding : maximum < Http3Spec.fieldPrefixMinimum sec.lines := exceeded
      simp [Http3Spec.fieldPrefixErrors, advertised, body, Http3Spec.errIf, exceeding]
    · rw [ite_eq_right large]
      have nextEncoding := encoding.putStream id { row with pending := [.frame (.headers sec)] }
        (encoding.streams id row found)
      split
      · exact WaitingPushProtocolRefines.limit ((blocked_limit_error nextEncoding).mp (by assumption))
      · rename_i within
        apply WaitingPushProtocolRefines.buffered bytes rest pfx payload head body countValid baseValid
        · obtain ⟨promise, present, _, unknown⟩ :=
            run_push_waits_for_promise configuration execution found pushed reading waiting
          exact ⟨run_receiving_push_client execution found pushed reading,
            unknown_promise_snapshot encoding present unknown, rawType.symm, rfl⟩
        · exact fun violation => within ((blocked_limit_error nextEncoding).mpr violation)
  · rw [ite_eq_left valid]
    apply WaitingPushProtocolRefines.prefix bytes payload
    apply arrived_prefix_failure head ⟨excess⟩ (sectionContext c state) id lines
    simpa only [sectionContext, tableView, ← same] using valid

#print axioms run_waiting_push_protocol_refines

end Http3Engine.Refinement

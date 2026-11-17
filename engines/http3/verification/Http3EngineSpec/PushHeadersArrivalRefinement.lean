import Http3EngineSpec.HeadersArrivalRefinement

namespace Http3Engine.Refinement

open Classical

theorem ready_push_headers_dispatch (c : Config) (state : Connection) (id push : Nat) (row : Stream)
    (sec : Section) (duplicates excess recover : Bool)
    (found : state.streams id = some row) (reading : row.receivingOpen = true)
    (pushed : row.kind = .push push) (authorized : PushReady state row) (empty : row.pending = [])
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
  simp [receiveFrame, found, reading, pushed, empty, placed, Frame.sec, Frame.unknownType,
    authorized, processFrame]

theorem run_ready_push_headers_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (sec : Section)
    (duplicates excess recover interim : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (pushed : row.kind = .push push) (authorized : PushReady state row)
    (empty : row.pending = [])
    (parsed : decodePeerFrame limits c state row raw = .ok (.headers sec)) :
    HeadersArrivalRefines limits c state id row raw sec excess recover interim
      (receiveFrame c state id (.headers sec) duplicates excess recover) := by
  have rawType := decoded_frame_type limits c state row raw (.headers sec) parsed
  by_cases placed : placementError c state row (.headers sec) = none
  · obtain ⟨bytes, pfx, lines, payload, read, same⟩ :=
      decoded_section_source limits c state row raw (.headers sec) sec (Or.inr ⟨push, pushed⟩) reading placed parsed rfl
    obtain ⟨rest, head, body⟩ := parsed_section_parts read
    have linesEqual : sec.lines = lines := by rw [same]; rfl
    rw [← linesEqual] at body
    rw [ready_push_headers_dispatch c state id push row sec duplicates excess recover found reading pushed authorized empty placed]
    by_cases valid : PrefixValid (settingsValues c.localSettings).table state.qpack.decoding.insertCount sec
    · rw [ite_eq_right (not_not.mpr valid)]
      have countValid : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
          state.qpack.decoding.insertCount pfx.encodedRequired = some sec.required := by
        simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.1
      have baseValid : Qpack.decodeBase sec.required pfx.sign pfx.delta = some sec.base := by
        simpa only [same, StartedSection.section, StartedSection.arrive, reconstructRequired, prefixBase] using valid.2
      by_cases large : ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize
      · rw [ite_eq_left large]
        apply HeadersArrivalRefines.oversized bytes rest pfx payload head
        obtain ⟨maximum, advertised, exceeded⟩ := large
        have exceeding : maximum < Http3Spec.fieldPrefixMinimum sec.lines := exceeded
        simp [Http3Spec.fieldPrefixErrors, advertised, body, Http3Spec.errIf, exceeding]
      · rw [ite_eq_right large]
        by_cases waiting : state.qpack.decoding.insertCount < sec.required
        · rw [ite_eq_left waiting]
          apply HeadersArrivalRefines.waiting bytes rest payload
          exact blocked_section_outcome ((initial_encoding_state c negotiated).run configuration execution)
            found empty head rfl countValid baseValid waiting ⟨excess⟩
        · rw [ite_eq_right waiting]
          apply HeadersArrivalRefines.interpreted bytes rest pfx payload head
          · exact bounded_section_refines head body c state id (settingsValues c.localSettings).fields excess
              countValid baseValid (Nat.le_of_not_lt waiting) (empty_not_held found empty)
          · exact run_decoded_headers_refines configuration execution id row found sec limits rest
              excess recover interim raw.payload.length body
    · rw [ite_eq_left valid]
      apply HeadersArrivalRefines.prefix bytes payload
      apply arrived_prefix_failure head ⟨excess⟩ (sectionContext c state) id lines
      simpa only [sectionContext, tableView, ← same] using valid
  · have error : placementError c state row (.headers sec) = some .frameUnexpected := by
      simp only [placementError, pushed] at placed ⊢
      split <;> simp_all
    have actual : receiveFrame c state id (.headers sec) duplicates excess recover =
        connectionError state .frameUnexpected := by
      simp [receiveFrame, found, reading, pushed, error]
    rw [actual]
    apply HeadersArrivalRefines.placement
    have phase : row.tunnel = true ∨ row.receiving.phase = .trailers ∨
        row.receiving.phase = .finished ∨ row.receiving.phase = .abandoned := by
      cases tunnel : row.tunnel <;> simp_all [placementError]; tauto
    rw [← rawType]
    rcases phase with tunnel | trailers | finished | abandoned <;>
      simp [frameType, Http3Spec.msgFrame, receivingMeaning, *, Http3Spec.FrameType.headers,
        Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType]

#print axioms ready_push_headers_dispatch
#print axioms run_ready_push_headers_refines

end Http3Engine.Refinement

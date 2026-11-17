import Http3EngineSpec.PushHeadersArrivalRefinement
import Http3EngineSpec.PushBufferingRules
import Http3EngineSpec.ReceiveWindowRun
import Http3EngineSpec.PromiseSnapshot

namespace Http3Engine.Refinement

open Classical

theorem unknown_promise_snapshot {c : Config} {state : Connection} (valid : EncodingState state)
    {push : Nat} {promise : Push} (found : state.pushes push = some promise)
    (unknown : promise.fields = none) :
    Http3Spec.WaitingForPushPromise (promiseSnapshot c state) push := by
  have absent := live_promises_lookup valid push
  simp only [found, Option.getD_some, unknown, Option.map_none] at absent
  unfold Http3Spec.WaitingForPushPromise promiseSnapshot
  cases selected : (livePromises state).find? (fun entry => entry.1 == push) with
  | none => rfl
  | some fields => simp [selected] at absent

theorem blocked_limit_error {c : Config} {state : Connection} (valid : EncodingState state) :
    BlockedLimitExceeded (settingsValues c.localSettings).blocked (Blocked state) ↔
      Qpack.BlockedLimitError (sectionContext c state) Qpack.dfConnection := by
  simpa only [Qpack.BlockedLimitError, sectionContext, tableView, and_true] using
    blocked_limit_protocol valid (settingsValues c.localSettings).blocked

inductive WaitingPushRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (sec : Section)
    (excess recover interim : Bool) : Connection → Prop where
  | checked (joined : HeadersArrivalRefines limits c state id row raw sec excess recover interim next) :
      WaitingPushRefines limits c state id push row raw sec excess recover interim next
  | limit (required : Qpack.BlockedLimitError
      (sectionContext c (putStream state id { row with pending := [.frame (.headers sec)] }))
      Qpack.dfConnection) :
      WaitingPushRefines limits c state id push row raw sec excess recover interim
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
        (sectionContext c (putStream state id { row with pending := [.frame (.headers sec)] }))
        Qpack.dfConnection) :
      WaitingPushRefines limits c state id push row raw sec excess recover interim
        (putStream state id { row with pending := [.frame (.headers sec)] })

theorem waiting_push_headers_dispatch (c : Config) (state : Connection) (id push : Nat) (row : Stream)
    (sec : Section) (duplicates excess recover : Bool)
    (found : state.streams id = some row) (reading : row.receivingOpen = true)
    (pushed : row.kind = .push push) (waiting : ¬ PushReady state row) (empty : row.pending = [])
    (placed : placementError c state row (.headers sec) = none) :
    receiveFrame c state id (.headers sec) duplicates excess recover =
      if ¬ PrefixValid (settingsValues c.localSettings).table state.qpack.decoding.insertCount sec then
        connectionError state .decompression
      else if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize then
        oversizedHeaders c state id row
      else if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.headers sec)] })) then
        connectionError (putStream state id { row with pending := [.frame (.headers sec)] }) .decompression
      else putStream state id { row with pending := [.frame (.headers sec)] } := by
  simp [receiveFrame, found, reading, pushed, empty, placed, Frame.sec, Frame.unknownType, waiting]

/-- A live push which is not ready is waiting for an actually absent
promise. Retaining its actual bytes is HTTP buffering, independently of
whether its RIC also blocks QPACK; the blocked-stream limit counts only RICs. -/
theorem run_waiting_push_headers_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (sec : Section)
    (duplicates excess recover interim : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (pushed : row.kind = .push push) (waiting : ¬ PushReady state row)
    (empty : row.pending = [])
    (parsed : decodePeerFrame limits c state row raw = .ok (.headers sec)) :
    WaitingPushRefines limits c state id push row raw sec excess recover interim
      (receiveFrame c state id (.headers sec) duplicates excess recover) := by
  have encoding := (initial_encoding_state c negotiated).run configuration execution
  have rawType := decoded_frame_type limits c state row raw (.headers sec) parsed
  by_cases placed : placementError c state row (.headers sec) = none
  · obtain ⟨bytes, pfx, lines, payload, read, same⟩ :=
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
        apply WaitingPushRefines.checked
        apply HeadersArrivalRefines.oversized bytes rest pfx payload head
        obtain ⟨maximum, advertised, exceeded⟩ := large
        have exceeding : maximum < Http3Spec.fieldPrefixMinimum sec.lines := exceeded
        simp [Http3Spec.fieldPrefixErrors, advertised, body, Http3Spec.errIf, exceeding]
      · rw [ite_eq_right large]
        have nextEncoding := encoding.putStream id { row with pending := [.frame (.headers sec)] }
          (encoding.streams id row found)
        split
        · exact WaitingPushRefines.limit ((blocked_limit_error nextEncoding).mp (by assumption))
        · rename_i within
          apply WaitingPushRefines.buffered bytes rest pfx payload head body countValid baseValid
          · obtain ⟨promise, present, _, unknown⟩ :=
              run_push_waits_for_promise configuration execution found pushed reading waiting
            exact ⟨run_receiving_push_client execution found pushed reading,
              unknown_promise_snapshot encoding present unknown, rawType.symm, rfl⟩
          · exact fun violation => within ((blocked_limit_error nextEncoding).mpr violation)
    · rw [ite_eq_left valid]
      apply WaitingPushRefines.checked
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
    apply WaitingPushRefines.checked
    apply HeadersArrivalRefines.placement
    have phase : row.tunnel = true ∨ row.receiving.phase = .trailers ∨
        row.receiving.phase = .finished ∨ row.receiving.phase = .abandoned := by
      cases tunnel : row.tunnel <;> simp_all [placementError]; tauto
    rw [← rawType]
    rcases phase with tunnel | trailers | finished | abandoned <;>
      simp [frameType, Http3Spec.msgFrame, receivingMeaning, *, Http3Spec.FrameType.headers,
        Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType]

#print axioms unknown_promise_snapshot
#print axioms blocked_limit_error
#print axioms run_waiting_push_headers_refines

end Http3Engine.Refinement

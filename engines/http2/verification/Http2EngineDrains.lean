import Http2EngineStarts

/-! # Draining the wire and notice queues refines the spec

The translated `Http2::step` on `DrainWire` and `DrainEvent`
(engines/http2/src) against the spec's `drainWire` and `drainEvent`
(`Interface.attempted`): from every state the relation `Represents` holds in,
the step returns, is a spec `Submission` with the accepted result, and keeps
the relation. The engine's queued octet count drops by the octets of the
transmission written (`transmissionBytes`); notices carry none.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineTable Http2EngineSweep Http2EngineSteps Http2EngineStarts
open Http2Spec Http2Spec.Interface

namespace Http2EngineDrains

/-! ## Octet counts -/

/-- The engine's count of a transmission's octets is the spec's. -/
theorem bytes_spec (r : fictionet_engine_http2.Role) (t : fictionet_engine_http2.Transmission) :
    ∃ n : U64, fictionet_engine_http2.Transmission.bytes t r = ok n ∧
      n.val = transmissionBytes (Http2EngineView.transmission r t) := by
  cases t with
  | Settings v =>
    obtain ⟨k, hk, hkv⟩ := entry_count_spec r v
    have hk6 : (Entries (role r) (settings v)).length ≤ 6 := by
      cases r <;> cases hm : v.max_concurrent_streams <;>
        cases hl : v.max_header_list_size <;> simp [Entries, role, settings, hm, hl]
    obtain ⟨n, hn, hnv⟩ := ok_of_spec (UScalar.mul_spec (x := 6#u64) (y := k)
      (by rw [hkv]; scalar_tac))
    refine ⟨n, by simp [fictionet_engine_http2.Transmission.bytes, hk, hn], ?_⟩
    have hp := settings_payload_length false
      ((Entries (role r) (settings v)).map protocolSetting)
    simp only [List.length_map] at hp
    rw [hnv, hkv]
    simp only [Http2EngineView.transmission, transmissionBytes, hp]
    rfl
  | SettingsAck =>
    exact ⟨0#u64, rfl, by simp [Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload]⟩
  | Ping ack data =>
    refine ⟨8#u64, rfl, ?_⟩
    simp [Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload]
  | Goaway last e =>
    refine ⟨8#u64, rfl, ?_⟩
    simp [Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload, Http2.beBytes]
  | CloseTransport =>
    exact ⟨0#u64, rfl, rfl⟩

/-- The engine's notices carry no octets (`noticeBytes`). -/
theorem notices_bytes (es : List fictionet_engine_http2.Event) :
    (es.map (noticeBytes ∘ Http2EngineView.notice)).sum = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases e <;> rfl

/-- The spec's queued octets, for a state whose notices are the engine's and
which keeps no field blocks: those of its wire queue. -/
theorem queued_wire (a : Interface.State) (r : fictionet_engine_http2.Role)
    (ws : List fictionet_engine_http2.Transmission) (es : List fictionet_engine_http2.Event)
    (hw : a.wire = ws.map (Http2EngineView.transmission r))
    (he : a.events = es.map Http2EngineView.notice) (hp : a.processFields = []) :
    queuedBytes a = ((ws.map (Http2EngineView.transmission r)).map transmissionBytes).sum := by
  simp only [queuedBytes, hw, he, hp, List.map_map, notices_bytes, List.map_nil, List.sum_nil,
    Nat.add_zero]

/-! ## The steps -/

/-- RFC 9113 sections 3.4 and 4: the driver wrote the transmission at the
head of the wire queue; the connection preface has been written. -/
theorem drain_wire_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .DrainWire = ok (true, x') ∧
      Submission a (input .DrainWire) true a' ∧ Represents bytes x' a' := by
  obtain ⟨ws, hws, haw⟩ := h.wire
  obtain ⟨es, -, hae⟩ := h.events
  obtain ⟨r', hpop, hr', hlen⟩ := pop_spec x.wire ws hws
  let a1 : Interface.State := { a with wire := a.wire.drop 1, prefaceDrained := true }
  have hatt : attempted {} a .drainWire = a1 := by
    obtain ⟨c, hc, hcn⟩ := h.content
    have hcontent := content_empty a .drainWire a.engine c hc hcn
      (by intro f d e; cases e) (by intro id n e; cases e)
    simp only [attempted, baseAdvance, enqueue] at hcontent ⊢
    apply state_ext <;> simp [a1, hcontent, h.processFields, h.fragments]
    intro h1 h2; rw [h2] at h1; simp at h1
  have hq0 := queued_wire a x.role ws es haw hae h.processFields
  have hq1 := queued_wire a1 x.role ws.tail es (by simp [a1, haw]) hae h.processFields
  obtain ⟨x1, hdrain, hrep⟩ : ∃ x1, fictionet_engine_http2.Http2.drain_wire x = ok x1 ∧
      Represents bytes x1 a1 := by
    unfold fictionet_engine_http2.Http2.drain_wire
    cases ws with
    | nil =>
      refine ⟨{ x with preface_drained := true, wire := r' }, by simp [hpop], ?_⟩
      exact { h with
        wire := ⟨[], hr', by simp [a1, haw]⟩
        prefaceDrained := rfl
        queuedBytes := by rw [h.queuedBytes, hq0, hq1]; rfl
        wireRoom := by rw [hlen]; exact h.wireRoom }
    | cons t rest =>
      obtain ⟨n, hn, hnv⟩ := bytes_spec x.role t
      have hle : n.val ≤ x.queued_bytes.val := by
        rw [h.queuedBytes, hq0, hnv]; simp
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (UScalar.sub_spec (x := x.queued_bytes) (y := n) hle)
      refine ⟨{ x with queued_bytes := q, preface_drained := true, wire := r' },
        by simp [hpop, hn, hq], ?_⟩
      exact { h with
        wire := ⟨rest, hr', by simp [a1, haw]⟩
        prefaceDrained := rfl
        queuedBytes := by
          show q.val = queuedBytes a1
          rw [hqv.1, hq1, h.queuedBytes, hq0, hnv]
          simp
        wireRoom := by rw [hlen]; exact h.wireRoom }
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes x1 a1 hrep
  refine ⟨x2, _, ?_, ⟨{}, ?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, hdrain, hsw]
  · simp [admitted, Input.localSubmission, input]
  · simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

/-- RFC 9113 section 8: the application took the oldest notice. -/
theorem drain_event_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .DrainEvent = ok (true, x') ∧
      Submission a (input .DrainEvent) true a' ∧ Represents bytes x' a' := by
  obtain ⟨es, hes, hae⟩ := h.events
  obtain ⟨ws, -, haw⟩ := h.wire
  obtain ⟨r', hpop, hr', hlen⟩ := pop_spec x.events es hes
  let a1 : Interface.State := { a with events := a.events.drop 1 }
  have hatt : attempted {} a .drainEvent = a1 := by
    obtain ⟨c, hc, hcn⟩ := h.content
    have hcontent := content_empty a .drainEvent a.engine c hc hcn
      (by intro f d e; cases e) (by intro id n e; cases e)
    simp only [attempted, baseAdvance, enqueue] at hcontent ⊢
    apply state_ext <;> simp [a1, hcontent, h.processFields, h.fragments]
    intro h1 h2; rw [h2] at h1; simp at h1
  have hq0 := queued_wire a x.role ws es haw hae h.processFields
  have hq1 := queued_wire a1 x.role ws es.tail haw (by simp [a1, hae]) h.processFields
  have hrep : Represents bytes { x with events := r' } a1 := { h with
    events := ⟨es.tail, hr', by simp [a1, hae]⟩
    queuedBytes := by
      show x.queued_bytes.val = queuedBytes a1
      rw [h.queuedBytes, hq0, hq1]
    eventRoom := by rw [hlen]; exact h.eventRoom }
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ a1 hrep
  refine ⟨x2, _, ?_, ⟨{}, ?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.drain_event, hpop, hsw]
  · simp [admitted, Input.localSubmission, input]
  · simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

end Http2EngineDrains

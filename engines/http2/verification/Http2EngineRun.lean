import Http2EngineDrains

/-! # A concrete run meets the step theorems' hypotheses

A client configuration built from the translated types. The translated
constructor `Http2::new` gives an engine for it, related to the spec's start
state (`Http2EngineStarts.starts`); from there the translated `step` takes a
clock tick, a round-trip estimate, a field-block drain, writing the preface
SETTINGS and a notice drain, each a spec step with the relation kept
(`Http2EngineSteps`, `Http2EngineDrains`). So the relation `Represents`
and every hypothesis of those theorems hold on a real run of the translated
code, not only by assumption.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineSteps Http2EngineStarts Http2EngineDrains
open Http2Spec Http2Spec.Interface

namespace Http2EngineRun

/-- The application's bytes: the run carries no authorities. -/
def bytes0 : Unit → List UInt8 := fun _ => []

/-- HPACK decoder limits (the decoder's, not the engine's). -/
def limits0 : Hpack.Limits := ⟨fun _ => 1 <<< 20, fun _ => 8⟩

def ours0 : fictionet_engine_http2.Settings :=
  { header_table_size := 4096#u32, enable_push := false,
    max_concurrent_streams := some 100#u32, initial_window_size := 1048576#u32,
    max_frame_size := 16384#u32, max_header_list_size := some 65536#u32 }

def config0 : fictionet_engine_http2.Config Unit :=
  { role := .Client, ours := ours0, authorities := alloc.vec.Vec.new (Unit × Unit),
    rtt_milliseconds := 100#u64, settings_processing_milliseconds := 5000#u64,
    reserved_stream_limit := 100#u64, queued_output_limit := 64#usize,
    outstanding_settings_limit := 4#usize, field_block_limit := 65536#u64,
    stored_stream_limit := 16#usize, receive_buffer_limit := 1048576#u64,
    queued_output_byte_limit := 1048576#u64 }

theorem usable0 : Usable config0 := by
  simp [Usable, config0, ours0, settings, Settings.Valid, Http2.maxWindow, Http2.minMaxFrameSize,
    Http2.maxMaxFrameSize, MaxWindow, MaxFrame]

theorem addressable0 : Addressable config0 := by
  simp [Addressable, config0]

/-- The run: start, a tick of 250 ms, a round-trip estimate of 40 ms,
draining the (empty) completed-field-block queue, writing the queued SETTINGS,
then draining the (empty) notice queue. Every state is related to
the spec state the spec's own steps reach. -/
theorem run0 : ∃ x0 a0, fictionet_engine_http2.Http2.new config0 = ok (some x0) ∧
    (config bytes0 limits0 config0).start = some a0 ∧ Represents bytes0 x0 a0 ∧
    ∃ x1 a1, fictionet_engine_http2.Http2.step x0 (.Tick 250#u64) = ok (true, x1) ∧
      Submission a0 (.tick 250) true a1 ∧ Represents bytes0 x1 a1 ∧
    ∃ x2 a2, fictionet_engine_http2.Http2.step x1 (.RttEstimate 40#u64) = ok (true, x2) ∧
      Submission a1 (.rttEstimate 40) true a2 ∧ Represents bytes0 x2 a2 ∧
    ∃ x3 a3, fictionet_engine_http2.Http2.step x2 .DrainFields = ok (true, x3) ∧
      Submission a2 .drainFields true a3 ∧ Represents bytes0 x3 a3 ∧
    ∃ x4 a4, fictionet_engine_http2.Http2.step x3 .DrainWire = ok (true, x4) ∧
      Submission a3 .drainWire true a4 ∧ Represents bytes0 x4 a4 ∧
    ∃ x5 a5, fictionet_engine_http2.Http2.step x4 .DrainEvent = ok (true, x5) ∧
      Submission a4 .drainEvent true a5 ∧ Represents bytes0 x5 a5 := by
  obtain ⟨r, hr, hiff, hrep⟩ := starts bytes0 limits0 config0
  have hstart := start_eq bytes0 limits0 config0
  rw [ite_eq_left_of_eq_true _ _ (eq_true usable0)] at hstart
  have hsome : r.isSome := hiff.mpr ⟨by rw [hstart]; rfl, addressable0⟩
  obtain ⟨x0, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨a0, ha0, h0⟩ := hrep x0 rfl
  rw [hstart] at ha0
  injection ha0 with ha0
  have hnow : x0.now.val = 0 := by rw [← h0.1.now, ← ha0]; rfl
  obtain ⟨x1, a1, hs1, hsub1, h1⟩ := tick_refines bytes0 x0 a0 h0.1 250#u64
    (by rw [hnow]; scalar_tac)
  obtain ⟨x2, a2, hs2, hsub2, h2⟩ := rtt_refines bytes0 x1 a1 h1 40#u64
  obtain ⟨x3, a3, hs3, hsub3, h3⟩ := drain_fields_refines bytes0 x2 a2 h2
  obtain ⟨x4, a4, hs4, hsub4, h4⟩ := drain_wire_refines bytes0 x3 a3 h3
  obtain ⟨x5, a5, hs5, hsub5, h5⟩ := drain_event_refines bytes0 x4 a4 h4
  exact ⟨x0, a0, hr, by rw [hstart, ha0], h0.1, x1, a1, hs1, hsub1, h1, x2, a2, hs2, hsub2, h2,
    x3, a3, hs3, hsub3, h3, x4, a4, hs4, hsub4, h4, x5, a5, hs5, hsub5, h5⟩

#print axioms run0

end Http2EngineRun

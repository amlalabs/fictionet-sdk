import Http2EngineFail
import Http2EnginePing

/-! # A concrete run meets the step theorems' hypotheses

A client configuration built from the translated types. The translated
constructor `Http2::new` gives an engine for it, related to the spec's start
state (`Http2EngineStarts.starts`), with the spec's memory bound. From there
the translated `step` takes a clock tick, a round-trip estimate, the write of
the preface SETTINGS (its acknowledgment timer starts at 250 ms), a tick past
the deadline (the 40 ms round trip plus 5,000 ms to process), the
SETTINGS timeout, which fails the connection (RFC 9113 section 6.5.3), the
write of the GOAWAY it queued, the drain of the error notice, and a drain of
the (empty) completed-field-block queue. Each step is the spec's `advance`
with the default options, with the relation kept (`Http2EngineSteps`,
`Http2EngineDrains`, `Http2EngineFail`), and `Memory.Bounded` holds at every
state, so `Represents` and every hypothesis of those theorems hold on a real
run of the translated code through a connection error, not only by
assumption.

Two refusals on real runs: `run_refused`, the clock (owner decision 1), and
`run_room`, a PING of ours refused for want of room after the first one was
taken and remembered.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineSteps Http2EngineStarts Http2EngineDrains Http2EngineFail
open Http2Spec Http2Spec.Interface

namespace Http2EngineRun

/-- The application's bytes: the run carries no authorities. -/
def bytes0 : Unit → List UInt8 := fun _ => []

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

/-- The run: start; a tick of 250 ms; a round-trip estimate of 40 ms;
writing the queued SETTINGS, whose timer starts at 250 ms; a tick of
5,100 ms, past the deadline of 250 + 40 + 5,000 ms; the SETTINGS timeout,
which fails the connection with SETTINGS_TIMEOUT and queues GOAWAY, the
close and the error notice; writing the GOAWAY; draining the error notice;
and draining the completed-field-block queue, empty on this run. Every state
is related to the spec state the default-option `advance` reaches and is
within the spec's memory bound. -/
theorem run0 (hpack : Hpack.Limits) : ∃ x0 a0, fictionet_engine_http2.Http2.new config0 = ok (some x0) ∧
    (config hpack bytes0 config0).start = some a0 ∧ Represents bytes0 x0 a0 ∧ Memory.Bounded a0 ∧
    ∃ x1 a1, fictionet_engine_http2.Http2.step x0 (.Tick 250#u64) = ok (true, x1) ∧
      Taken a0 (.tick 250) a1 ∧ Represents bytes0 x1 a1 ∧ Memory.Bounded a1 ∧
    ∃ x2 a2, fictionet_engine_http2.Http2.step x1 (.RttEstimate 40#u64) = ok (true, x2) ∧
      Taken a1 (.rttEstimate 40) a2 ∧ Represents bytes0 x2 a2 ∧ Memory.Bounded a2 ∧
    ∃ x3 a3, fictionet_engine_http2.Http2.step x2 .DrainWire = ok (true, x3) ∧
      Taken a2 .drainWire a3 ∧ Represents bytes0 x3 a3 ∧ Memory.Bounded a3 ∧
      a2.wire.head?.isSome ∧ a3.engine.settingsSentAt = [250] ∧
    ∃ x4 a4, fictionet_engine_http2.Http2.step x3 (.Tick 5100#u64) = ok (true, x4) ∧
      Taken a3 (.tick 5100) a4 ∧ Represents bytes0 x4 a4 ∧ Memory.Bounded a4 ∧
    ∃ x5 a5, fictionet_engine_http2.Http2.step x4 .SettingsTimeout = ok (true, x5) ∧
      Taken a4 .settingsTimeout a5 ∧ Represents bytes0 x5 a5 ∧ Memory.Bounded a5 ∧
      a4.engine.failure = none ∧ a5.engine.failure = some .settingsTimeout ∧
      a5.wire = [.frame (.goaway 0 .settingsTimeout []), .closeTransport] ∧
      a5.events = [⟨.error .settingsTimeout, none, []⟩] ∧
    ∃ x6 a6, fictionet_engine_http2.Http2.step x5 .DrainWire = ok (true, x6) ∧
      Taken a5 .drainWire a6 ∧ Represents bytes0 x6 a6 ∧ Memory.Bounded a6 ∧
      a5.wire.head? = some (.frame (.goaway 0 .settingsTimeout [])) ∧
      a6.wire = [.closeTransport] ∧
    ∃ x7 a7, fictionet_engine_http2.Http2.step x6 .DrainEvent = ok (true, x7) ∧
      Taken a6 .drainEvent a7 ∧ Represents bytes0 x7 a7 ∧ Memory.Bounded a7 ∧
      a6.events.head? = some ⟨.error .settingsTimeout, none, []⟩ ∧ a7.events = [] ∧
    ∃ x8 a8, fictionet_engine_http2.Http2.step x7 .DrainFields = ok (true, x8) ∧
      Taken a7 .drainFields a8 ∧ Represents bytes0 x8 a8 ∧ Memory.Bounded a8 := by
  obtain ⟨r, hr, hiff, hrep⟩ := starts hpack bytes0 config0
  have hstart := start_eq hpack bytes0 config0
  rw [ite_eq_left_of_eq_true _ _ (eq_true usable0)] at hstart
  have hsome : r.isSome := hiff.mpr ⟨by rw [hstart]; rfl, addressable0⟩
  obtain ⟨x0, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨a0, ha0, h0, b0⟩ := hrep x0 rfl
  rw [hstart] at ha0
  injection ha0 with ha0
  subst ha0
  have hnow0 : x0.now.val = 0 := by rw [← h0.now]; rfl
  obtain ⟨x1, a1, hs1, ⟨ad1, rfl⟩, h1⟩ := tick_refines bytes0 x0 _ h0 250#u64
    (by rw [hnow0]; scalar_tac)
  have b1 := bounded_taken ⟨ad1, rfl⟩ b0
  obtain ⟨x2, a2, hs2, ⟨ad2, rfl⟩, h2⟩ := rtt_refines bytes0 x1 _ h1 40#u64
  have b2 := bounded_taken ⟨ad2, rfl⟩ b1
  obtain ⟨x3, a3, hs3, ⟨ad3, rfl⟩, h3⟩ := drain_wire_refines bytes0 x2 _ h2
  have b3 := bounded_taken ⟨ad3, rfl⟩ b2
  have hnow3 : x3.now.val = 250 := by rw [← h3.now]; decide +kernel
  obtain ⟨x4, a4, hs4, ⟨ad4, rfl⟩, h4⟩ := tick_refines bytes0 x3 _ h3 5100#u64
    (by rw [hnow3]; scalar_tac)
  have b4 := bounded_taken ⟨ad4, rfl⟩ b3
  obtain ⟨x5, a5, hs5, ⟨ad5, rfl⟩, h5⟩ := settings_timeout_refines bytes0 x4 _ h4 b4
  have b5 := bounded_taken ⟨ad5, rfl⟩ b4
  obtain ⟨x6, a6, hs6, ⟨ad6, rfl⟩, h6⟩ := drain_wire_refines bytes0 x5 _ h5
  have b6 := bounded_taken ⟨ad6, rfl⟩ b5
  obtain ⟨x7, a7, hs7, ⟨ad7, rfl⟩, h7⟩ := drain_event_refines bytes0 x6 _ h6
  have b7 := bounded_taken ⟨ad7, rfl⟩ b6
  obtain ⟨x8, a8, hs8, ⟨ad8, rfl⟩, h8⟩ := drain_fields_refines bytes0 x7 _ h7
  have b8 := bounded_taken ⟨ad8, rfl⟩ b7
  refine ⟨x0, _, hr, by rw [hstart], h0, b0,
    x1, _, hs1, ⟨ad1, rfl⟩, h1, b1,
    x2, _, hs2, ⟨ad2, rfl⟩, h2, b2,
    x3, _, hs3, ⟨ad3, rfl⟩, h3, b3, by decide +kernel, by decide +kernel,
    x4, _, hs4, ⟨ad4, rfl⟩, h4, b4,
    x5, _, hs5, ⟨ad5, rfl⟩, h5, b5,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    x6, _, hs6, ⟨ad6, rfl⟩, h6, b6, by decide +kernel, by decide +kernel,
    x7, _, hs7, ⟨ad7, rfl⟩, h7, b7, by decide +kernel, by decide +kernel,
    x8, _, hs8, ⟨ad8, rfl⟩, h8, b8⟩

#print axioms run0

/-- A refusal on a real run (owner decision 1, fail closed): from the start,
a tick to the last millisecond the 64-bit clock holds is taken; one more
millisecond is outside the supported domain, and the translated `step`
refuses it with the engine state unchanged, as the spec refuses it under
every option set (its `advance` leaves the state as it was). -/
theorem run_refused (hpack : Hpack.Limits) : ∃ x0 a0,
    fictionet_engine_http2.Http2.new config0 = ok (some x0) ∧
    (config hpack bytes0 config0).start = some a0 ∧ Represents bytes0 x0 a0 ∧ Memory.Bounded a0 ∧
    ∃ x1 a1, fictionet_engine_http2.Http2.step x0 (.Tick 18446744073709551615#u64) = ok (true, x1) ∧
      Taken a0 (.tick 18446744073709551615) a1 ∧ Represents bytes0 x1 a1 ∧ Memory.Bounded a1 ∧
      a1.engine.now = 18446744073709551615 ∧ a1.engine.failure = none ∧
      fictionet_engine_http2.Http2.step x1 (.Tick 1#u64) = ok (false, x1) ∧
      (∀ o, admitted o a1 (.tick 1) = false) ∧ advance engineOptions a1 (.tick 1) = a1 := by
  obtain ⟨r, hr, hiff, hrep⟩ := starts hpack bytes0 config0
  have hstart := start_eq hpack bytes0 config0
  rw [ite_eq_left_of_eq_true _ _ (eq_true usable0)] at hstart
  have hsome : r.isSome := hiff.mpr ⟨by rw [hstart]; rfl, addressable0⟩
  obtain ⟨x0, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨a0, ha0, h0, b0⟩ := hrep x0 rfl
  rw [hstart] at ha0
  injection ha0 with ha0
  subst ha0
  have hnow0 : x0.now.val = 0 := by rw [← h0.now]; rfl
  obtain ⟨x1, a1, hs1, ⟨ad1, ha1⟩, h1⟩ := tick_refines bytes0 x0 _ h0 18446744073709551615#u64
    (by intro _; rw [hnow0]; scalar_tac)
  have b1 := bounded_taken ⟨ad1, ha1⟩ b0
  have hfa : a1.engine.failure = none := by rw [← ha1]; decide +kernel
  have hnowa : a1.engine.now = 18446744073709551615 := by rw [← ha1]; decide +kernel
  have hf1 : x1.failure = none := by
    have := h1.failure
    rw [hfa] at this
    cases e : x1.failure with
    | none => rfl
    | some _ => rw [e] at this; cases this
  have hnow1 : x1.now.val = 18446744073709551615 := by rw [← h1.now, hnowa]
  obtain ⟨hs2, no⟩ := tick_refused bytes0 x1 _ h1 1#u64 hf1 (by rw [hnow1]; scalar_tac)
  refine ⟨x0, _, hr, by rw [hstart], h0, b0, x1, a1, hs1, ⟨ad1, ha1⟩, h1, b1, hnowa, hfa, hs2, no,
    ?_⟩
  show advance engineOptions a1 (input (.Tick 1#u64)) = a1
  simp only [advance, no engineOptions, Bool.false_eq_true, ↓reduceIte]

#print axioms run_refused

/-- A refused input leaves the spec state as it was. -/
theorem advance_refused {o : Options} {s : Interface.State} {i : Interface.Input}
    (h : admitted o s i = false) : advance o s i = s := by
  simp only [advance, h, Bool.false_eq_true, ↓reduceIte]

/-- `config0` with room for two pending output descriptors. -/
def configRoom : fictionet_engine_http2.Config Unit :=
  { config0 with queued_output_limit := 2#usize }

theorem usableRoom : Usable configRoom := by
  simp [Usable, configRoom, config0, ours0, settings, Settings.Valid, Http2.maxWindow,
    Http2.minMaxFrameSize, Http2.maxMaxFrameSize, MaxWindow, MaxFrame]

theorem addressableRoom : Addressable configRoom := by
  simp [Addressable, configRoom, config0]

/-- The opaque data of the run's PINGs. -/
def pingData : Std.Array U8 8#usize := Array.repeat 8#usize 7#u8

/-- A refusal for want of room on a real run: the start state holds the
preface SETTINGS, one of the two descriptors the configuration allows. A
PING of ours fits and is taken: it is queued, and remembered with its
key and the streams closed when it was sent (none on this run). A second PING would be a third descriptor: the translated `step`
refuses it with the engine state unchanged, and the spec refuses it under
every option set (RFC 9113 sections 5.2 and 10.5, `admitted`). -/
theorem run_room (hpack : Hpack.Limits) : ∃ x0 a0,
    fictionet_engine_http2.Http2.new configRoom = ok (some x0) ∧
    (config hpack bytes0 configRoom).start = some a0 ∧ Represents bytes0 x0 a0 ∧
    Memory.Bounded a0 ∧ outputWork a0 = 1 ∧
    ∃ x1 a1, fictionet_engine_http2.Http2.step x0 (.Ping pingData) = ok (true, x1) ∧
      Taken a0 (.ping (pingData.val.map octet)) a1 ∧ Represents bytes0 x1 a1 ∧
      Memory.Bounded a1 ∧
      a1.wire.getLast? = some (.frame (.ping false (pingData.val.map octet))) ∧
      a1.engine.pings = [Interface.pingKey (pingData.val.map octet)] ∧
      a1.engine.pingClosed = [(Interface.pingKey (pingData.val.map octet), [])] ∧
      outputWork a1 = a1.outputLimit ∧
      fictionet_engine_http2.Http2.step x1 (.Ping pingData) = ok (false, x1) ∧
      (∀ o, admitted o a1 (.ping (pingData.val.map octet)) = false) ∧
      advance engineOptions a1 (.ping (pingData.val.map octet)) = a1 := by
  obtain ⟨r, hr, hiff, hrep⟩ := starts hpack bytes0 configRoom
  have hstart := start_eq hpack bytes0 configRoom
  rw [ite_eq_left_of_eq_true _ _ (eq_true usableRoom)] at hstart
  have hsome : r.isSome := hiff.mpr ⟨by rw [hstart]; rfl, addressableRoom⟩
  obtain ⟨x0, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨a0, ha0, h0, b0⟩ := hrep x0 rfl
  rw [hstart] at ha0
  injection ha0 with ha0
  subst ha0
  obtain ⟨t1, x1, hs1, ad1, h1, -⟩ := Http2EnginePing.ping_steps bytes0 pingData x0 _ h0 b0
  have ht1 : t1 = true := by rw [← ad1]; decide +kernel
  subst ht1
  have b1 := bounded_taken ⟨ad1, rfl⟩ b0
  obtain ⟨t2, x2, hs2, ad2, -, no2⟩ := Http2EnginePing.ping_steps bytes0 pingData x1 _ h1 b1
  have ht2 : t2 = false := by rw [← ad2]; decide +kernel
  subst ht2
  obtain ⟨hx, no⟩ := no2 rfl
  rw [hx] at hs2
  refine ⟨x0, _, hr, by rw [hstart], h0, b0, by decide +kernel, x1, _, hs1, ⟨ad1, rfl⟩, h1, b1,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hs2, no, ?_⟩
  exact advance_refused (no engineOptions)

#print axioms run_room

end Http2EngineRun

import Http1Engine.Effect.Returns.DecoderBody

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

theorem begin_head (run : d.begin = ok next) : next.state = .Head := by
  obtain ⟨_, _, ready⟩ := Http1BridgeDecoder.begin_spec d
  cases ok_eq_ok.mp (ready.symm.trans run)
  rfl

theorem reached_body (path : DecoderPath d) (away : d.state ≠ .Head) : BodyReady d := by
  induction path with
  | initial made =>
    obtain ⟨valid, start⟩ := initial_bounds made
    exact body_start valid start
  | begin _ run _ => exact absurd (begin_head run) away
  | response _ run _ =>
    rw [Http1BridgeDecoder.response_spec] at run
    exact absurd (begin_head run) away
  | @step before next seg st history run ih =>
    by_cases head : before.state = .Head
    · have start := (head_result head run).resolve_right (fun more => away more.1)
      exact body_start (decoder_state (.step history run)).1 start
    · obtain ⟨pair, read, ready⟩ := body_turn (ih head) head seg
      rw [ok_eq_ok.mp (read.symm.trans run)] at ready
      exact ready.ready
  | eof history run _ => exact body_start (decoder_state (.eof history run)).1 (eof_exit run)

/-- Every represented segment can be handed to a decoder built and
driven by the engine, including one of length `usize::MAX`. -/
theorem reached_step (path : DecoderPath d) (seg : Slice U8) : Returns (d.step seg) := by
  by_cases head : d.state = .Head
  · exact reached_head path head seg
  obtain ⟨pair, read, _⟩ := body_turn (reached_body path head) head seg
  exact ⟨pair, read⟩

end Http1EngineReturns

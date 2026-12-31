import Http1Engine.Effect.Returns.DecoderHead

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

theorem off_head (away : d.state ≠ .Head) (run : d.step seg = ok (st, next)) :
    next.state ≠ .Head ∧ Http1DecoderBody.BodyEvent st.event := by
  by_cases live : ∀ a, d.state ≠ .Stopped a
  · have post := decoder_step_body _ _ away live run
    exact ⟨post.not_head, post.out.body_event⟩
  obtain ⟨a, stopped⟩ := Classical.not_forall.mp live
  simp only [ne_eq, not_not] at stopped
  rw [Decoder.step, Decoder.step_loop.eq_1] at run
  simp only [Decoder.advance, stopped, uncurry_apply_pair, bind_ok, ↓reduceIte] at run
  rw [Decoder.step_loop.eq_1] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  cases ok_eq_ok.mp run
  exact ⟨away, Or.inl rfl⟩

theorem decoder_state (path : DecoderPath d) : DecoderBounds d ∧ HeadReady d := by
  induction path with
  | initial made =>
    obtain ⟨valid, away⟩ := initial_bounds made
    exact ⟨valid, fun head => absurd head away.away⟩
  | begin _ run ih => exact ih.1.restart run
  | @response before next asked _ run ih =>
    have valid : DecoderBounds {before with asked} := ⟨ih.1.fits, ih.1.head, ih.1.trailers⟩
    exact valid.restart run
  | @step before _ seg _ _ run ih =>
    refine ⟨ih.1.transfer (decoder_step_meta _ _ run), ?_⟩
    by_cases head : before.state = .Head
    · exact ((head_turn ih.1 ih.2 head seg).2 run).ready
    · exact fun still => absurd still (off_head head run).1
  | eof _ run ih =>
    exact ⟨ih.1.transfer (decoder_end_meta _ run).dmeta, fun head => absurd head (eof_exit run).away⟩

theorem reached_end (path : DecoderPath d) : Returns d.end :=
  head_eof (decoder_state path).1 (decoder_state path).2

theorem reached_head (path : DecoderPath d) (head : d.state = .Head) (seg : Slice U8) :
    Returns (d.step seg) :=
  (head_turn (decoder_state path).1 (decoder_state path).2 head seg).1

end Http1EngineReturns

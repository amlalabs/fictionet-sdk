import Http1Engine.Effect.Returns.DecoderState
import Http1Engine.Effect.Returns.DecoderData
import Http1TrailerPart

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

open Http1DecoderChunked Http1DecoderRun Http1TrailerPart

/-- Outside the head, a read is either one advance or a run through a
chunked body with the line reader and the trailer scanner in sync. -/
inductive BodyReady (d : Decoder H L) : Prop where
  | plain (plain : Offer.Plain d)
  | chunks {b : BodyLimits} {start : Decoder H L} {tp : TrailerPart b start}
      {owed : Bool} {p c : List U8} (reading : ChInv b start tp d owed p c)

theorem body_start (valid : DecoderBounds d) (start : Offer.BodyStart d) : BodyReady d := by
  rcases start with one | ⟨size, line⟩
  · exact .plain one
  let limits : BodyLimits :=
    ⟨d.budget.val, d.config.limits.max_trailer.val, d.config.limits.max_field_line.val⟩
  have layout : Layout limits d := ⟨valid.trailers, valid.fits, rfl, rfl⟩
  exact .chunks (start_chunked limits d (readerPart layout) size line rfl true)

private theorem stopped_reader (a : http1.head.After) (stop : d.state = .Stopped a) :
    BodyReady d := .plain (by simp [Offer.Plain, stop])

structure BodyResult (seg : Slice U8) (d : Decoder H L) (st : Step) : Prop where
  ready : BodyReady d
  progress : BodyZero st
  bound : Http1DecoderChunks.Within seg st
  eats : Eats seg st

theorem body_turn (ready : BodyReady d) (away : d.state ≠ .Head) (seg : Slice U8) :
    ∃ pair, d.step seg = ok pair ∧ BodyResult seg pair.2 pair.1 := by
  by_cases live : ∀ a, d.state ≠ .Stopped a
  case neg =>
    obtain ⟨a, stopped⟩ := Classical.not_forall.mp live
    have state := Classical.byContradiction stopped
    obtain ⟨pair, read, post⟩ := plain_step (d := d) (by simp [Offer.Plain, state]) seg
    exact ⟨pair, read, { ready := .plain post.plain, progress := post.idle, bound := post.within, eats := post.eats }⟩
  cases ready with
  | plain one =>
    obtain ⟨pair, read, post⟩ := plain_step one seg
    exact ⟨pair, read, { ready := .plain post.plain, progress := post.idle, bound := post.within, eats := post.eats }⟩
  | chunks reading =>
    refine (chunked_bounded _ _ _ _ _ _ _ seg reading).elim fun out result => ?_
    obtain ⟨final, run, bound, post⟩ := result
    have zero : BodyZero out := by
      intro atStart event
      have stoppedNow : out.stop ≠ none := by
        intro moving
        have more : stopped out = false := by simp [stopped, moving]
        have againNow : again out = true := by
          cases report : out.event
          · contradiction
          · simp [again, report]
        have progress := (post.right more).right.right.left againNow
        exact Nat.ne_of_gt progress atStart
      refine ⟨stoppedNow, fun span reported => ?_⟩
      exact stoppedNow ((decoder_step_body d seg away live run).out.content_unstopped span reported)
    refine ⟨(out, final), run, { ready := ?_, progress := zero, bound := bound, eats := ?_ }⟩
    rotate_left
    · intro silent moving
      dsimp only at silent moving
      exact (post.right (by simp [stopped, moving])).2.2.2 (by simp [again, silent])
    cases stop : out.stop with
    | none =>
      have more : stopped out = false := by simp [stopped, stop]
      exact .chunks (post.right more).right.left
    | some a =>
      exact stopped_reader a ((decoder_step_body d seg away live run).out.stop_state a stop)

end Http1EngineReturns

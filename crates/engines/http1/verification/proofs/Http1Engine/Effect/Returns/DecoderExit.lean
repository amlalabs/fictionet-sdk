import Http1Engine.Effect.Http1.DecoderPath
import Http1DecoderRespExists

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

private theorem request_exit {rest f out} (run : d.request_done rest f out = ok (next, st)) :
    Offer.BodyStart next := by
  unfold Decoder.request_done at run
  obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  refine (bind_eq_ok.mp run).elim fun res pair => ?_
  obtain ⟨_, _, verdict⟩ := res
  obtain ⟨_, run⟩ := pair
  simp only [uncurry_apply_pair] at run
  cases verdict
  · exact (Offer.enter run).1
  · unfold Decoder.stop at run
    cases ok_eq_ok.mp run
    simp [Offer.BodyStart, Offer.Plain]
  · cases ok_eq_ok.mp run
    simp [Offer.BodyStart, Offer.Plain]

private theorem response_exit {rest f out} (run : d.response_done rest f out = ok (next, st)) :
    Offer.BodyStart next := by
  rw [Http1DecoderBody.response_done_eq] at run
  invert run
  all_goals first | exact (Offer.enter run).1 | (cases ok_eq_ok.mp run; simp [Offer.BodyStart, Offer.Plain])

theorem head_result (before : d.state = .Head) (run : d.step seg = ok (st, next)) :
    Offer.BodyStart next ∨ (next.state = .Head ∧ st.event = none ∧ st.stop = none) := by
  have read := step_in_head d seg before run
  unfold Decoder.head at read
  iterate 2 obtain ⟨_, _, read⟩ := bind_eq_ok.mp read
  split at read
  · cases ok_eq_ok.mp read
    exact Or.inr ⟨before, rfl, rfl⟩
  refine (bind_eq_ok.mp read).elim fun result pair => ?_
  obtain ⟨⟨f, n⟩, first⟩ := result
  obtain ⟨scanned, read⟩ := pair
  have state := Http1DecoderBody.scan_state d _ _ scanned
  simp only [uncurry_apply_pair, lift, bind_ok] at read
  obtain ⟨mid, origin, read⟩ := bind_eq_ok.mp read
  obtain ⟨_, _, read⟩ := bind_eq_ok.mp read
  split at read
  · cases ok_eq_ok.mp read
    split at origin <;> cases ok_eq_ok.mp origin <;> exact Or.inr ⟨state.trans before, rfl, rfl⟩
  left
  split at read
  · obtain ⟨pair, done, read⟩ := bind_eq_ok.mp read
    cases ok_eq_ok.mp read
    exact request_exit (next := pair.1) (st := pair.2) done
  · obtain ⟨pair, done, read⟩ := bind_eq_ok.mp read
    cases ok_eq_ok.mp read
    exact response_exit (next := pair.1) (st := pair.2) done

theorem head_quiet (before : d.state = .Head) (run : d.step seg = ok (st, next))
    (after : next.state = .Head) : st.event = none ∧ st.stop = none := by
  exact (head_result before run).elim (fun start => absurd after start.away) And.right

theorem eof_exit (run : d.end = ok (st, next)) : Offer.BodyStart next := by
  rw [Http1DecoderBody.end_eq] at run
  refine (bind_eq_ok.mp run).elim fun pair calls => ?_
  obtain ⟨mid, out⟩ := pair
  obtain ⟨first, last⟩ := calls
  simp only [uncurry_apply_pair] at last
  split at last
  · cases ok_eq_ok.mp last
    simp [Offer.BodyStart, Offer.Plain]
  · rename_i stopped
    cases ok_eq_ok.mp last
    split at first
    · simp only [lift, bind_ok] at first
      split at first
      · exact request_exit first
      · cases ok_eq_ok.mp first
        simp [core.option.Option.is_none] at stopped
    · unfold Decoder.finish Decoder.stop at first
      cases ok_eq_ok.mp first
      simp [Offer.BodyStart, Offer.Plain]
    · rename_i state
      cases ok_eq_ok.mp first
      simp [Offer.BodyStart, Offer.Plain, state]
    · cases ok_eq_ok.mp first
      simp [core.option.Option.is_none] at stopped

end Http1EngineReturns

import Http1Engine.Effect.Returns.DecoderTotal
import Http1Engine.Effect.Returns.ScanCount

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

/-- The cursor and the offsets of every content event fit in the slice passed to the decoder. -/
theorem step_within (path : DecoderPath d) (run : d.step seg = ok (st, next)) :
    Http1DecoderChunks.Within seg st := by
  by_cases head : d.state = .Head
  · obtain ⟨valid, ready⟩ := decoder_state path
    refine ⟨head_count valid ready head run, fun span report => ?_⟩
    have kinds := (Http1DecoderBody.head_ok d seg _ rfl rfl (step_in_head d seg head run)).2.2.1
    simp [Http1DecoderBody.HeadShape, report] at kinds
  obtain ⟨pair, read, result⟩ := body_turn (reached_body path head) head seg
  cases ok_eq_ok.mp (read.symm.trans run)
  exact result.bound

theorem head_side (run : d.step seg = ok (st, next)) :
    ((st.event = some .RequestHead ∨ ∃ e, st.event = some (.RejectedHead e)) → d.server = true) ∧
    (st.event = some .ResponseHead → d.server = false) := by
  by_cases head : d.state = .Head
  · have kinds := decoder_step_head_enter d seg head run
    cases side : d.server
    · cases kinds.client_event side <;> grind only
    · cases kinds.server_event side <;> grind only
  have kinds := (off_head head run).2
  unfold Http1DecoderBody.BodyEvent at kinds
  grind only

open Http1EngineLengthBody (tailSlice)

theorem offset_fits (bytes : Slice U8) (base : Usize) {n : Usize}
    (limit : n.val ≤ (tailSlice bytes base).length) : base.val + n.val ≤ Usize.max := by
  unfold tailSlice at limit
  split at limit
  · have size : bytes.length ≤ Usize.max := bytes.property
    simp [Slice.length, Slice.drop] at limit
    simp only [Slice.length] at *
    omega
  · simp [Slice.length, Array.to_slice, Std.Array.empty] at limit
    scalar_tac

end Http1EngineReturns

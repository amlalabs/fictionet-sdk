import FictionetEngineDhcp.Groups.inside
import DhcpEngine.Effect.Client.Inside
import DhcpEngine.Effect.Send.Defs
import FictionetEngineDhcp.Groups.span_octets

/-! # `span_octets`, the one place proofs read it

Form: one outcome, stated by the answer's octets (`span_octets_spec`): the
span's octets, none when the span does not lie in the arena (`inside`).
`span_octets_spec` is the only proof that unfolds `span_octets`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

/-- `span_octets`: the octets of a span, none when it does not lie in the arena. -/
theorem span_octets_spec (values : Slice U8) (span : server.config.Span) :
    ∃ s, span_octets values span = ok s ∧ s.val = DhcpEngineSend.spanOctets values.val span := by
  unfold span_octets
  rw [inside_eq, bind_ok]
  by_cases h : span.start.val + span.length.val ≤ values.val.length
  · simp only [h, decide_true, ↓reduceIte]
    obtain ⟨e, he, hev⟩ := DhcpEffect.ok_of_spec
      (Usize.add_spec (x := span.start) (y := span.length) (by scalar_tac))
    rw [he, bind_ok]
    obtain ⟨sub, hsub, hsubv⟩ := DhcpEffect.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := span.start, «end» := e } values (by scalar_tac) (by scalar_tac))
    simp only [core.slice.index.Slice.index, hsub]
    refine ⟨sub, rfl, ?_⟩
    rw [hsubv.1, hev]
    simp [DhcpEngineSend.spanOctets, h, List.slice]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨sub, hsub, hsubv⟩ := DhcpEffect.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize } values (by scalar_tac))
    simp only [core.slice.index.Slice.index, hsub]
    refine ⟨sub, rfl, ?_⟩
    rw [hsubv.1]
    simp [DhcpEngineSend.spanOctets, h, List.slice]

end DhcpEngineClient

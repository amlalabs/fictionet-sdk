import FictionetEngineDhcp.Groups.hardware
import DhcpEngine.Effect.Client.Hardware
import DhcpEngine.Effect.Client.SpanOctets
import DhcpEngine.Effect.Client.Same
import FictionetEngineDhcp.Groups.identifier_is

/-! # `identifier_is`, the one place proofs read it

Form: one outcome, `identifier_is_eq`: whether `x` is the client identifier
the configuration sends (`DhcpEngineSend.clientIdOf`), read through
`span_octets`, `hardware` and `same`. `identifier_is_eq` is the only proof
that unfolds `identifier_is`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

/-- `identifier_is`: `x` is the client identifier the configuration sends. -/
theorem identifier_is_eq (cfg : ClientConfig) (values x : Slice U8) :
    identifier_is cfg values x =
      ok (decide (DhcpEngineSend.clientIdOf cfg values.val = some x.val)) := by
  unfold identifier_is DhcpEngineSend.clientIdOf
  cases hc : cfg.client_id with
  | Absent => simp
  | Octets id =>
    obtain ⟨s, hs, hsv⟩ := span_octets_spec values id
    simp only [hs, bind_ok, same_u8_eq, hsv, Option.some.injEq]
  | Hardware =>
    obtain ⟨hw, hhw, hhwv⟩ := hardware_spec cfg
    have hlenx : (Slice.len x).val = x.val.length := by simp [Slice.len]
    cases hx : x.val with
    | nil =>
      have h0 : Slice.len x = 0#usize := by
        apply UScalar.eq_of_val_eq
        rw [hlenx, hx]
        rfl
      simp [h0]
    | cons a t =>
      have h0 : ¬ Slice.len x = 0#usize := by
        intro h0
        have := congrArg UScalar.val h0
        rw [hlenx, hx] at this
        simp at this
      have hpos : 0 < x.val.length := by rw [hx]; simp
      have hidx : Slice.index_usize x 0#usize = ok a := by
        simp [Slice.index_usize, hx]
      have hfrom : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) x { start := 1#usize } =
          ok (x.drop 1#usize) := by
        simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index]
        have h1 : (1#usize).val ≤ x.length := by
          simp only [Slice.length]
          rw [hx]
          simp
        simp [hx]
      simp only [h0, ↓reduceIte, hidx, bind_ok, hhw, hfrom, same_u8_eq, hhwv]
      simp only [Option.some.injEq]
      have h1v : (1#usize).val = 1 := rfl
      by_cases ha : a = cfg.htype
      · subst ha
        simp [h1v, hx]
      · have ha' : cfg.htype ≠ a := fun h => ha h.symm
        simp [h1v, hx, ha, ha']

end DhcpEngineClient

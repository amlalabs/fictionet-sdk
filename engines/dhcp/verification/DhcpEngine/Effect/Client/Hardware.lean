import FictionetEngineDhcp.Groups.hardware
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Send.Defs

/-! # `hardware`, the one place proofs read it

Form: one outcome, stated by the answer's octets (`hardware_spec`): the
first `hlen` octets of 'chaddr', all of it when `hlen` is past 16.
`hardware_spec` is the only proof that unfolds `hardware`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

/-- `hardware`: the first `hlen` octets of 'chaddr'. -/
theorem hardware_spec (cfg : ClientConfig) :
    ∃ s, hardware cfg = ok s ∧ s.val = DhcpEngineSend.hwOf cfg := by
  unfold hardware
  have hcast : lift (UScalar.cast .Usize cfg.hlen) = ok (UScalar.cast .Usize cfg.hlen) := rfl
  rw [hcast, bind_ok]
  have hv : (UScalar.cast .Usize cfg.hlen).val = cfg.hlen.val := by scalar_tac
  have hlen : cfg.chaddr.val.length = 16 := cfg.chaddr.property
  by_cases h : UScalar.cast .Usize cfg.hlen ≤ 16#usize
  · have h' : cfg.hlen.val ≤ 16 := by
      have := (UScalar.le_equiv _ _).1 h
      simp only [hv] at this
      simpa using this
    have hle : (UScalar.cast .Usize cfg.hlen).val ≤ (Array.to_slice cfg.chaddr).length := by
      simp [Array.to_slice, Slice.length, hlen, hv, h']
    simp only [h, ↓reduceIte, Array.index_SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, hle]
    exact ⟨_, rfl, by simp [List.slice, Array.to_slice, DhcpEngineSend.hwOf, hv]⟩
  · have h' : 16 < cfg.hlen.val := by
      have hn : ¬ (UScalar.cast .Usize cfg.hlen).val ≤ (16#usize).val :=
        fun hh => h ((UScalar.le_equiv _ _).2 hh)
      simp only [hv] at hn
      simp at hn
      omega
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Array.to_slice, DhcpEngineSend.hwOf]
    rw [List.take_of_length_le (by omega)]
    exact Slice.from_val _ _

end DhcpEngineClient

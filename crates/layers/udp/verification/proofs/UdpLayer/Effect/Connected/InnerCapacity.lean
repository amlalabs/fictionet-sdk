import FictionetLayerUdp.Groups.connected_inner_capacity
import Library
import UdpLayer.Effect.Header

/-! # `connected::inner_capacity`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

theorem header_octets : ∃ n, connected.HEADER_OCTETS = ok n ∧ n.val = 8 :=
  ⟨_, by unfold connected.HEADER_OCTETS; rfl, by
    simp [UScalar.cast_val_eq, UdpLayerSend.header_val]⟩

theorem max_payload : ∃ n, connected.MAX_PAYLOAD = ok n ∧ n.val = 65527 := by
  obtain ⟨h, eight, value⟩ := header_octets
  unfold connected.MAX_PAYLOAD
  rw [eight]
  obtain ⟨n, sub, left⟩ := Library.ok_of_spec
    (U32.sub_spec (x := UScalar.cast .U32 core.num.U16.MAX) (y := h) (by rw [value]; decide))
  refine ⟨n, by simpa [lift] using sub, ?_⟩
  rw [left.1, value]
  decide

/-- What is left for the data of a datagram that may have `outer` octets: all
but the header's eight, and never more than the Length field counts. -/
theorem inner_capacity_effect (outer : U32) :
    ∃ n, connected.inner_capacity outer = ok n ∧ n.val = min (outer.val - 8) 65527 := by
  obtain ⟨h, eight, value⟩ := header_octets
  obtain ⟨most, max, limit⟩ := max_payload
  have rest : (core.num.U32.saturating_sub outer h).val = outer.val - 8 := by
    simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, Nat.zero_max] at value ⊢
    rw [value]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) outer.bv.isLt)
  unfold connected.inner_capacity
  rw [eight, max]
  simp only [bind_ok, lift]
  split <;> rename_i less <;> refine ⟨_, rfl, ?_⟩ <;> scalar_tac

end UdpEffect

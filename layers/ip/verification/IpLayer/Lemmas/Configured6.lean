import FictionetLayerIp

/-! # `CONFIGURED6`: the eight places of IP's configured IPv6 table -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerSix

private theorem spec_ok_exists {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- `CONFIGURED6` is eight. -/
theorem configured6_eq : CONFIGURED6 = ok 8#usize := by
  unfold CONFIGURED6 ADDRESSES
  obtain ⟨v, hv, hvv⟩ := spec_ok_exists (UScalar.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv]
  congr 1
  scalar_tac

end IpLayerSix

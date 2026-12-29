import CoreProofs.Lemmas.AddressSame

/-! # Two addresses compared with `!=` -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses

set_option autoImplicit false

namespace UdpEffect

theorem address_ne (a b : Address) :
    ∃ other, core.cmp.PartialEq.ne.trait_default Address.Insts.CoreCmpPartialEqAddress a b =
        ok other ∧ (other = false ↔ a = b) :=
  ⟨!decide (a = b), by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      AddressSame.address_eq], by simp⟩

end UdpEffect

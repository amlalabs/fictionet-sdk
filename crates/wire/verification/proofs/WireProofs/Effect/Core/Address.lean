module

public import CidrFacts
public import WireProofs.Lemmas.Header
import all FictionetCore.Groups.addresses_Address_v4
import all FictionetCore.Groups.addresses_Address_v6
import all FictionetCore.Groups.addresses_PrefixTooLong

@[expose] public section

/-! # Effect lemmas for `fictionet_core.addresses`

The only module in `wire` that unfolds `Cidr.new`.
-/

open Aeneas Aeneas.Std Result WP
open fictionet_core

namespace WireEffectCore

/-- `Cidr::new` keeps an address and a length that fits it, and refuses a longer one. -/
theorem cidr_new (address : fictionet_core.addresses.Address) (length : U8) :
    fictionet_core.addresses.Cidr.new address length =
      ok (if length.val ≤ (NetHeader.specAddress address).width then .Ok ⟨address, length⟩ else .Err ()) := by
  split <;> rename_i fits <;> unfold fictionet_core.addresses.Cidr.new <;> cases address <;>
    simp only [NetHeader.specAddress, NetworkSpec.Address.width] at fits <;>
    simp only [bind_ok] <;>
    first | rw [ite_eq_right (by scalar_tac)] | rw [ite_eq_left (by scalar_tac)]

end WireEffectCore

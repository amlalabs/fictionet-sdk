import IpLayer.Top.Rfc.Hosts

/-! # An IPv6 address and its prefix length are what the rules of IP read of them -/

open Aeneas.Std fictionet_core.addresses
open IpLayerHost IpLayerSend IpLayerWire

set_option autoImplicit false

namespace StackAccept

/-- No two of them read the same. -/
theorem cidr6Of_injective : Function.Injective cidr6Of := by
  rintro ⟨a, x⟩ ⟨b, y⟩ same
  obtain ⟨address, size⟩ := Prod.mk.inj same
  cases UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt a) (u128_lt b) address)
  cases UScalar.eq_of_val_eq size
  rfl

end StackAccept

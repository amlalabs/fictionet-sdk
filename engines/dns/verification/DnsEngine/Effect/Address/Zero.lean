import FictionetEngineDns

/-! # `Address::ZERO`, the one place proofs read it

`Address::ZERO` is the IPv4 address 0.0.0.0: sixteen zero octets, not wide.
`address_zero_wide` and `address_zero_addr` state it; they are the only
proofs that unfold `Address.ZERO`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lib

theorem address_zero_wide : Address.ZERO.wide = false := by
  unfold Address.ZERO; rfl

theorem address_zero_addr : Address.ZERO.addr = Array.repeat 16#usize 0#u8 := by
  unfold Address.ZERO; rfl

theorem address_zero_addr_val : Address.ZERO.addr.val = List.replicate 16 0#u8 := by
  rw [address_zero_addr, Array.repeat_val]; rfl

end DnsEffect.Lib

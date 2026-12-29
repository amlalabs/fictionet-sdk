import FictionetEngineDns
import CoreProofs.Lemmas.AddressSame

/-! # `tick::unspecified`, the one place proofs read it

An address is unspecified when it is `0.0.0.0` or `::`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsEffect.Tick

/-- Whether an address is `0.0.0.0` or `::`. -/
def isUnspecified : Address → Bool
  | .V4 octets => decide (octets = Array.repeat 4#usize 0#u8)
  | .V6 octets => decide (octets = Array.repeat 16#usize 0#u8)

theorem unspecified_eq (a : Address) : tick.unspecified a = ok (isUnspecified a) := by
  cases a <;> exact AddressSame.octets_eq _ _

end DnsEffect.Tick

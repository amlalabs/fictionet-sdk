import FictionetEngineDns

/-! # `HIGH_PORTS`, the one place proofs read it

`HIGH_PORTS` is the count of ports from 1024 up (65536 - 1024), the room
the resolver's source ports come from. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lib

theorem high_ports_eq : HIGH_PORTS = 64512#u64 := by
  unfold HIGH_PORTS; rfl

theorem high_ports_val : HIGH_PORTS.val = 64512 := by
  rw [high_ports_eq]; rfl

end DnsEffect.Lib

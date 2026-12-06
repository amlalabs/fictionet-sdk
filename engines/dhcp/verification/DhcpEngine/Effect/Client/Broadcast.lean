import FictionetEngineDhcp.Groups.BROADCAST

/-! # `BROADCAST`, the one place proofs read it

Form: one equation lemma (`broadcast_eq`).

The limited broadcast address, 255.255.255.255 (RFC 2131 §4.1), where the
client sends while it has no server to address. `broadcast_eq` is the only
proof that unfolds `BROADCAST`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem broadcast_eq : BROADCAST = 4294967295#u32 := by
  unfold BROADCAST
  rfl

end DhcpEffect

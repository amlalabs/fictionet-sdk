import FictionetEngineDhcp

/-! # `reply::BROADCAST`, the one place proofs read it

`reply::BROADCAST`: the limited broadcast address, 255.255.255.255.

Form: a constant. `BROADCAST_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem BROADCAST_eq : server.reply.BROADCAST = 4294967295#u32 := by
  unfold server.reply.BROADCAST
  rfl

end DhcpServerEffect

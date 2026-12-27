import FictionetEngineDhcp

/-! # `acknowledge::acked`, the one place proofs read it

`acked ctx address lease out`: the DHCPACK `receive::grant` builds.

Form: straight-line (one outcome). `acked_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerAck

/-- The effect lemma of `acknowledge::acked`. -/
theorem acked_eq (ctx : server.select.Context) (a : U32) (lease : Duration) (out : Slice U8) :
    server.acknowledge.acked ctx a lease out = server.receive.grant ctx .Ack a lease out := by
  unfold server.acknowledge.acked
  rfl

end DhcpServerAck

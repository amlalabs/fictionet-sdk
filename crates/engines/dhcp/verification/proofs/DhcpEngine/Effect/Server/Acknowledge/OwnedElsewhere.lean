import DhcpEngine.Record.Address
import FictionetEngineDhcp

/-! # `acknowledge::owned_elsewhere`, the one place proofs read it

`owned_elsewhere config b now_s`: row `b` is a live lease (not released)
that has run out (`table::active`) on an address this server is not the
authority for (`receive::authority`).

Form: straight-line (one outcome). `owned_elsewhere_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerAck

/-- Whether a lease is kept (not released). -/
def keptOf : server.LeaseState → Bool
  | .Live => true
  | .Released => false

/-- The effect lemma of `acknowledge::owned_elsewhere`. -/
theorem owned_elsewhere_eq (config : server.config.Config) (b : server.Binding) (now : U64)
    {act auth : Bool} (ha : server.table.active b now = ok act)
    (hu : server.receive.authority config (num b.address) = ok auth) :
    server.acknowledge.owned_elsewhere config b now = ok (keptOf b.state && !act && !auth) := by
  unfold server.acknowledge.owned_elsewhere
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  cases hs : b.state <;> simp [ha, hu, keptOf]

end DhcpServerAck

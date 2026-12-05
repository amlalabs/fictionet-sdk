import FictionetEngineDhcp

/-! # `acknowledge::keeps_expiry`, the one place proofs read it

`keeps_expiry request`: a DHCPREQUEST that names a valid server and asks
for no lease time keeps its binding's expiry.

Form: straight-line (one outcome). `keeps_expiry_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerAck

/-- The effect lemma of `acknowledge::keeps_expiry`. -/
theorem keeps_expiry_eq (r : server.request.Request) :
    server.acknowledge.keeps_expiry r =
      ok ((match r.server_id with
        | .Valid _ => true
        | _ => false) && r.lease.isNone) := by
  unfold server.acknowledge.keeps_expiry
  cases r.server_id <;> cases r.lease <;> simp

end DhcpServerAck

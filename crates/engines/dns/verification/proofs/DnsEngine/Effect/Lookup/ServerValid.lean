import FictionetEngineDns

/-! # `lookup::server_valid`, the one place proofs read it

A server can be asked when its port is not zero. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsEffect.Lookup

theorem server_valid_eq (e : Endpoint) :
    lookup.server_valid e = ok (decide (0 < e.port.val)) := rfl

end DnsEffect.Lookup

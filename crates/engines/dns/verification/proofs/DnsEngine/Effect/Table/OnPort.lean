import FictionetEngineDns

/-! # `OnPort::test`: an endpoint on this port, the one place proofs read it

`onPort_test` answers whether the row's port is the one asked for. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsEffect.Table

theorem onPort_test (self : table.OnPort) (row : Endpoint) :
    table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test self row =
      ok (decide (row.port = self)) := rfl

end DnsEffect.Table

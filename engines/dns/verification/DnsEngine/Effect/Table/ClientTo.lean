import FictionetEngineDns

/-! # `ClientTo::test`: a connection this endpoint opened to this server, the one place proofs read it

`clientTo_test` states the test with the `Endpoint::same` call it makes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

theorem clientTo_test (self : table.ClientTo) (row : Connection) :
    table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test self row =
      if row.client then Endpoint.same row.remote self else ok false := rfl

end DnsEffect.Table

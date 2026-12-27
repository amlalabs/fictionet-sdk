import FictionetEngineDns

/-! # `Uses::test`: an output that writes on this connection, the one place proofs read it

`uses_test` states the test as the `Queued::uses` call it makes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

theorem uses_test (self : table.Uses) (row : Queued) :
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test self row = Queued.uses row self := rfl

end DnsEffect.Table

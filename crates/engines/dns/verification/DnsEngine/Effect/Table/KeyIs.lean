import FictionetEngineDns

/-! # `KeyIs::test`: the connection with this key, the one place proofs read it

`keyIs_test` answers whether the row's key is the one asked for. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

theorem keyIs_test (self : table.KeyIs) (row : Connection) :
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test self row =
      ok (decide (row.key = self)) := rfl

end DnsEffect.Table

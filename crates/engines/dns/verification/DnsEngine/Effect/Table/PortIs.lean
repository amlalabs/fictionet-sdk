import FictionetEngineDns

/-! # `PortIs::test`: this port, the one place proofs read it

`portIs_test` answers whether the row is the port asked for. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

theorem portIs_test (self : table.PortIs) (row : U16) :
    table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test self row =
      ok (decide (row = self)) := rfl

end DnsEffect.Table

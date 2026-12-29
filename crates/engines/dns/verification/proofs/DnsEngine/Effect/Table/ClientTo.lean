import FictionetEngineDns
import CoreProofs.Lemmas.AddressSame

/-! # `ClientTo::test`: a connection this endpoint opened to this server, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

theorem clientTo_test (self : table.ClientTo) (row : Connection) :
    table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test self row =
      ok (row.client && decide (row.remote = self)) := by
  simp only [table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test,
    AddressSame.endpoint_eq]
  cases row.client <;> simp

end DnsEffect.Table

import FictionetEngineDns
import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Table.Any

/-! # `Foreign::test`: an endpoint whose address is none of the unicast addresses, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsEffect.Table

theorem foreign_test {P : Usize} (self : table.Foreign P) (row : Endpoint) :
    table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test self row =
      ok (decide (row.address ∉ live self.unicast self.count)) := by
  unfold table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test
  rw [any_eq _ _ _ _ (fun a => decide (a = row.address))
    (fun a _ => AddressSame.address_eq a row.address), bind_ok]
  simp

end DnsEffect.Table

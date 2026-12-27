import FictionetEngineDns
import DnsEngine.Effect.Table.Any

/-! # `Foreign::test`: an endpoint whose address is none of the unicast addresses, the one place proofs read it

`foreign_test` states the test with the `Address::is_of` calls it makes, read through `table::any`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

/-- `Foreign`'s test, for an `Address::is_of` that answers `isOf` on the
unicast addresses it reads: no live unicast address is the row's. -/
theorem foreign_test {P : Usize} (self : table.Foreign P) (row : Endpoint)
    (isOf : Address → Bool)
    (h : ∀ a ∈ live self.unicast self.count, Address.is_of a row = ok (isOf a)) :
    table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test self row =
      ok (!(live self.unicast self.count).any isOf) := by
  unfold table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test
  rw [any_eq _ _ _ _ isOf (fun a ha => h a ha), bind_ok]
  cases (live self.unicast self.count).any isOf <;> rfl

end DnsEffect.Table

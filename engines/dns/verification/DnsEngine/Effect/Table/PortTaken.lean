import FictionetEngineDns
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.FromPort

/-! # `PortTaken::test`: a lookup with a UDP transmission from this port, the one place proofs read it

`portTaken_test` answers whether a live transmission of the lookup goes from the port. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

variable {S A : Usize}

/-- `PortTaken`'s test: a live transmission of the lookup goes from the port. -/
theorem portTaken_test (self : table.PortTaken) (row : Pending S A) :
    table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok ((live row.attempts row.attempt_count).any (fromPort self.port)) := by
  unfold table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_eq _ _ _ _ _ (fun a _ => fromPort_test self.port a)

end DnsEffect.Table

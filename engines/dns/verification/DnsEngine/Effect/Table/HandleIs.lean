import FictionetEngineDns

/-! # `HandleIs::test`: the lookup with this handle, the one place proofs read it

`handleIs_test` answers whether the lookup's handle is the one asked for. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

variable {S A : Usize}

theorem handleIs_test (self : table.HandleIs) (row : Pending S A) :
    table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok (decide (row.request.handle = self)) := rfl

end DnsEffect.Table

import FictionetEngineDns

/-! # `QueryOf::test`: a query of the lookup with this handle, the one place proofs read it

`queryOf_test` answers `queryOf`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

/-- A query of the lookup with handle `handle`. -/
def queryOf (handle : U64) (row : Queued) : Bool :=
  match row with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Connect _ _ => false
  | .Close _ => false
  | .Failed _ _ => false

theorem queryOf_test (self : table.QueryOf) (row : Queued) :
    table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued.test self row =
      ok (queryOf self row) := by
  cases row <;> rfl

end DnsEffect.Table

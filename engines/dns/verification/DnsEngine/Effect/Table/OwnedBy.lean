import FictionetEngineDns

/-! # `OwnedBy::test`: an output of the lookup with this handle, the one place proofs read it

`ownedBy_test` answers `ownedBy`: the lookup's queries and its result. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

/-- An output of the lookup with handle `handle`: its queries and its result. -/
def ownedBy (handle : U64) (row : Queued) : Bool :=
  match row with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Connect _ _ => false
  | .Close _ => false
  | .Failed h _ => decide (h = handle)

theorem ownedBy_test (self : table.OwnedBy) (row : Queued) :
    table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued.test self row =
      ok (ownedBy self row) := by
  cases row <;> rfl

end DnsEffect.Table

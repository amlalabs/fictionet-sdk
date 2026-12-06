import FictionetEngineDns
import DnsEngine.Effect.Table.Any

/-! # `Transmission::test` on a lookup: a transmission on this route with this ID, the one place proofs read it

`transmission_pending_test` states the test with the transmission tests it makes on the lookup's live transmissions, read through `table::any`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

variable {S A : Usize}

/-- `Transmission`'s lookup test, for an attempt test that answers `sameTx` on
the lookup's live transmissions. -/
theorem transmission_pending_test (self : table.Transmission) (row : Pending S A)
    (sameTx : Attempt → Bool)
    (h : ∀ a ∈ live row.attempts row.attempt_count,
      table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test self a = ok (sameTx a)) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok ((live row.attempts row.attempt_count).any sameTx) := by
  unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_eq _ _ _ _ sameTx h

end DnsEffect.Table

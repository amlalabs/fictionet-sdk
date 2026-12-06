import FictionetEngineDns
import DnsEngine.Effect.Table.Any

/-! # `OnTcp::test` on a lookup: a transmission on this connection, the one place proofs read it

`onTcp_pending_test` states the test with the `Route::is_tcp` calls it makes on the lookup's live transmissions, read through `table::any`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

variable {S A : Usize}

/-- `OnTcp`'s lookup test, for a `Route::is_tcp` that answers `isTcp` on the
lookup's live transmissions. -/
theorem onTcp_pending_test (self : table.OnTcp) (row : Pending S A) (isTcp : Attempt → Bool)
    (h : ∀ a ∈ live row.attempts row.attempt_count, Route.is_tcp a.route self = ok (isTcp a)) :
    table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok ((live row.attempts row.attempt_count).any isTcp) := by
  unfold table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_eq _ _ _ _ isTcp (fun a ha => h a ha)

end DnsEffect.Table

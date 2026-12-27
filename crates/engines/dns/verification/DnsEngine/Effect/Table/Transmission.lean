import FictionetEngineDns

/-! # `Transmission::test` on a transmission: this route and this ID, the one place proofs read it

`transmission_attempt_test` states the test with the `Route::same` call it makes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

theorem transmission_attempt_test (self : table.Transmission) (row : Attempt) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test self row =
      if row.id != self.id then ok false else Route.same row.route self.route := rfl

end DnsEffect.Table

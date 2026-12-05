import FictionetEngineDns

/-! # `RttFor`'s `Test<Rtt>` instance, the one place proofs read it

`remembered` and `remember` look up the RTT cache by an `RttFor` key, the
pair `(local, remote)`; the key's test on a row is `Rtt::is_for`.
`rttForKey loc rem` is the key the code builds, written once here. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Rtt

/-- The cache key `remembered` and `remember` build for a pair. -/
def rttForKey (loc rem : Endpoint) : rtt.RttFor := rtt.RttFor.mk loc rem

theorem rttForKey_local (loc rem : Endpoint) : (rttForKey loc rem).local = loc := rfl

theorem rttForKey_remote (loc rem : Endpoint) : (rttForKey loc rem).remote = rem := rfl

/-- The key's test on a row: `Rtt::is_for` with the key's pair. -/
theorem rtt_for_test_eq (k : rtt.RttFor) (row : Rtt) :
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt.test k row =
      Rtt.is_for row k.local k.remote := rfl

theorem rtt_for_test_key (loc rem : Endpoint) (row : Rtt) :
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt.test (rttForKey loc rem) row =
      Rtt.is_for row loc rem := rfl

end DnsEffect.Rtt

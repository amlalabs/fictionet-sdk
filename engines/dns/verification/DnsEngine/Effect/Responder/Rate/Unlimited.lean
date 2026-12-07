import FictionetEngineDns.Groups.responder_rate_RateLimit

/-! # `RateLimit::unlimited`, the one place proofs read it

`unlimited` constructs a rate limiter with `RateConfig::DEFAULT` (disabled,
`responses_per_second = 0`) and the given accounts storage. This file is the
only one that unfolds `responder.rate.RateLimit.unlimited`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- The effect lemma of `RateLimit::unlimited`. -/
theorem unlimited_eq {T : Type _}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (accounts : T) :
    responder.rate.RateLimit.unlimited asRef asMut accounts =
      ok { config := responder.rate.RateConfig.DEFAULT, accounts } := by
  unfold responder.rate.RateLimit.unlimited
  rfl

end DnsEffect.Responder.Rate

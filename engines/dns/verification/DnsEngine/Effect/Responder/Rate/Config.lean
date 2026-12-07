import FictionetEngineDns.Groups.responder_rate_RateLimit

/-! # `RateLimit::config`, the one place proofs read it

`config` returns the limiter's `RateConfig`. This file is the only one that
unfolds `responder.rate.RateLimit.impl.config`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- The effect lemma of `RateLimit::config`. -/
theorem config_eq {T : Type _}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (self : responder.rate.RateLimit T) :
    responder.rate.RateLimit.impl.config asRef asMut self = ok self.config := by
  unfold responder.rate.RateLimit.impl.config
  rfl

end DnsEffect.Responder.Rate

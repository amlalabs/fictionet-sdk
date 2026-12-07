import FictionetEngineDns.Groups.responder_rate_RateConfig

/-! # `RateConfig::with_rate`, the one place proofs read it

`with_rate` returns `RateConfig::DEFAULT` with `responses_per_second` replaced.
This file is the only one that unfolds `responder.rate.RateConfig.with_rate`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- The effect lemma of `RateConfig::with_rate`. -/
theorem with_rate_eq (responses_per_second : Std.U32) :
    responder.rate.RateConfig.with_rate responses_per_second =
      ok { responder.rate.RateConfig.DEFAULT with responses_per_second } := by
  unfold responder.rate.RateConfig.with_rate
  rfl

end DnsEffect.Responder.Rate

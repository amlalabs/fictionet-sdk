import FictionetEngineDns.Groups.responder_rate_signed

/-! # `rate::signed`, the one place proofs read it

`signed` widens a `u32` rate or window parameter into a non-negative `i64`.
This file is the only one that unfolds `responder.rate.signed`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- The effect lemma of `rate::signed`. -/
theorem signed_eq (value : Std.U32) :
    responder.rate.signed value = ok (UScalar.hcast .I64 value) := by
  unfold responder.rate.signed
  rfl

/-- The integer value of `signed value` is `value.val`. -/
theorem signed_val (value : Std.U32) :
    (UScalar.hcast .I64 value).val = (value.val : Int) := by
  have h := UScalar.hcast_inBounds_spec .I64 value (by scalar_tac)
  simpa [lift] using h

end DnsEffect.Responder.Rate

import FictionetEngineDns.Groups.responder_rate_Account
import FictionetEngineDns.Groups.responder_rate_RateConfig

/-! # Rate-limiter invariants

`RateConfigOk` states the parameter bounds enforced by `RateLimit::new`.
`AccountInv` states the token-bucket invariant of one account slot: its
balance stays between `-(responses_per_second * window_s)` and
`responses_per_second`, and when `slip > 0` its slip counter stays strictly
below `slip`. -/

open Aeneas Aeneas.Std fictionet_engine_dns

set_option autoImplicit false

namespace DnsResponderRate

/-- Validated parameter bounds for a `RateConfig`. -/
structure RateConfigOk (c : responder.rate.RateConfig) : Prop where
  window_pos : 1 ≤ c.window_s.val
  window_le : c.window_s.val ≤ 3600
  slip_le : c.slip.val ≤ 10
  ipv4_le : c.ipv4_prefix_bits.val ≤ 32
  ipv6_le : c.ipv6_prefix_bits.val ≤ 128

/-- Token-bucket balance and slip-counter bounds for a single account slot. -/
structure AccountInv (c : responder.rate.RateConfig) (a : responder.rate.Account) : Prop where
  floor_le : a.used = true →
    -((c.responses_per_second.val : Int) * (c.window_s.val : Int)) ≤ a.balance.val
  le_rate : a.used = true →
    a.balance.val ≤ (c.responses_per_second.val : Int)
  slipped_lt : a.used = true → 0 < c.slip.val → a.slipped.val < c.slip.val

/-- An unused account trivially satisfies `AccountInv`. -/
theorem accountInv_unused (c : responder.rate.RateConfig) (a : responder.rate.Account)
    (h : a.used = false) : AccountInv c a :=
  { floor_le := fun hu => by rw [h] at hu; cases hu
    le_rate := fun hu => by rw [h] at hu; cases hu
    slipped_lt := fun hu _ => by rw [h] at hu; cases hu }

end DnsResponderRate

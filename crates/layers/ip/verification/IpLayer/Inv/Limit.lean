import IpLayer.Lemmas.Host.IsDirect4

/-! # `LimitInv`: the ICMPv6 error limiter and the RFC history of errors -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerQueue

/-- Token-bucket invariant linking `lim : icmp.Limit` (100 ms ticks, `BURST = 10`,
refill +1 per 100 ms tick) to the history `past` of ICMPv6 error origination
timestamps (in milliseconds), giving an exact mathematical bijection with
`Icmp6RateLimited 9 1 (past.map (· / 100))` (RFC 4443 2.4 (f)):
* `lim.tokens ≤ 10` (`BURST`),
* every recorded time `x ∈ past` has `x / 100 ≤ lim.last.val / 100`,
* `Icmp6RateLimited 9 1 (past.map (· / 100))` holds,
* upper potential: for every tick `t`, `count(past, ≥ t) + lim.tokens ≤ 10 + (last/100 - t)`,
* tightness: whenever `lim.tokens < 10`, some tick `t ≤ last/100` achieves equality,
  so `Limit.take` returns `false` if and only if appending `now` violates `Icmp6RateLimited 9 1`. -/
structure LimitInv (lim : icmp.Limit) (past : List Nat) : Prop where
  tokens_le : lim.tokens.val ≤ 10
  past_le_last : ∀ x ∈ past, x / 100 ≤ lim.last.val / 100
  rate_limited : Icmp6RateLimited 9 1 (past.map (· / 100))
  /-- Upper potential: per tick `t`, the errors since `t` plus the tokens left stay within the
  burst plus the refills since `t`. -/
  potential : ∀ t, (past.filter (fun x => decide (t ≤ x / 100))).length + lim.tokens.val ≤
    10 + (lim.last.val / 100 - t)
  /-- Tightness: below a full bucket some tick `t ≤ last / 100` meets the potential exactly. -/
  tight : lim.tokens.val < 10 →
    ∃ t, t ≤ lim.last.val / 100 ∧
      (past.filter (fun x => decide (t ≤ x / 100))).length + lim.tokens.val =
        10 + (lim.last.val / 100 - t)

end IpLayerQueue

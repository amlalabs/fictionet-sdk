import Udp.Spec.Host.Arrival

/-! # An unclaimed arrival's recommended outcome, by name

`Udp.Host.ArrivalRecommended` at `.unclaimed pu`: the arrival's context, the
allowed outcome, and Port Unreachable asked for when no rule forbids the ICMP
error (RFC 1122 3.2.2, 4.1.3.1). `unclaimedRecommended_iff` turns it into
`UnclaimedRecommended` and back; the spec is unchanged. -/

set_option autoImplicit false

namespace UdpClause

open Udp.Host

/-- The facts of `ArrivalRecommended st s a (.unclaimed pu)` at context `ctx`, by name. -/
structure UnclaimedRecommended (st : State) (s : ReceiveSettings) (a : Arrival) (pu : Bool)
    (ctx : Udp.RecvCtx) : Prop where
  /-- The arrival's context. -/
  ctx_eq : a.ctx s = some ctx
  /-- The outcome is allowed. -/
  allowed : ArrivalAllowedIn st s ctx a (.unclaimed pu)
  /-- Port Unreachable when no rule forbids the ICMP error. -/
  unreachable : ¬ IcmpErrorForbidden a ctx.addrs → pu = true

theorem unclaimedRecommended_iff {st : State} {s : ReceiveSettings} {a : Arrival} {pu : Bool} :
    ArrivalRecommended st s a (.unclaimed pu) ↔ ∃ ctx, UnclaimedRecommended st s a pu ctx := by
  constructor
  · rintro ⟨ctx, h1, h2, h3⟩
    exact ⟨ctx, { ctx_eq := h1, allowed := h2, unreachable := h3 }⟩
  · rintro ⟨ctx, h⟩
    exact ⟨ctx, h.ctx_eq, h.allowed, h.unreachable⟩

end UdpClause

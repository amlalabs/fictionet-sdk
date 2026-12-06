import FictionetEngineDhcp.Groups.server_quota_other_offer
import DhcpEngine.Effect.Server.Quota.SameHardware
import DhcpEngine.Effect.Server.Table.SameKey

/-! # `quota::other_offer`, the one place proofs read it

`other_offer o now_ms pool key hw`: whether offer row `o` is held at `now_ms`
for another client in `hw`'s normalized hardware bucket.

Form: straight-line boolean test (`otherOffer`). `other_offer_eq` is the only
proof that unfolds `server.quota.other_offer`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerView

set_option autoImplicit false

namespace DhcpServerQuota

/-- Pure model of `quota::other_offer`. -/
def otherOffer (o : server.Offer) (now_ms : U64) (pool : Usize)
    (key : server.Key) (hw : server.Hardware) : Bool :=
  if now_ms ≥ o.held_until_ms then false
  else if sameHardware o.hardware hw then
    if o.pool != pool then true else !(decide (keyOf o.key = keyOf key))
  else false

/-- The effect lemma of `quota::other_offer`. -/
theorem other_offer_eq (o : server.Offer) (now_ms : U64) (pool : Usize)
    (key : server.Key) (hw : server.Hardware)
    (hok : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.quota.other_offer o now_ms pool key hw = ok (otherOffer o now_ms pool key hw) := by
  unfold server.quota.other_offer otherOffer
  by_cases hexp : now_ms ≥ o.held_until_ms
  · simp only [hexp, ↓reduceIte]
  · simp only [hexp, ↓reduceIte, same_hardware_eq, bind_ok]
    cases sameHardware o.hardware hw with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      by_cases hp : (o.pool != pool) = true
      · simp only [hp, ↓reduceIte]
      · have hpf : (o.pool != pool) = false := Bool.eq_false_iff.2 hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, same_key_eq o.key key hok hk, bind_ok]
        cases decide (keyOf o.key = keyOf key) <;> rfl

end DhcpServerQuota

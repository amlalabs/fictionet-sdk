import FictionetEngineDhcp.Groups.server_quota_same_hardware_loop
import DhcpEngine.Effect.Server.Quota.SameHardware
import DhcpEngine.Effect.Server.Table.SameKey
import DhcpEngine.Effect.Server.Table.Active
import FictionetEngineDhcp.Groups.server_quota_other_lease

/-! # `quota::other_lease`, the one place proofs read it

`other_lease b now_s pool key hw`: whether binding row `b` is a live lease at
`now_s` for another client in `hw`'s normalized hardware bucket.

Form: straight-line boolean test (`otherLease`). `other_lease_eq` is the only
proof that unfolds `server.quota.other_lease`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerView

set_option autoImplicit false

namespace DhcpServerQuota

/-- Pure model of `quota::other_lease`. -/
def otherLease (b : server.Binding) (now_s : U64) (pool : Usize)
    (key : server.Key) (hw : server.Hardware) : Bool :=
  if activeAt b now_s.val then
    if sameHardware b.hardware hw then
      if b.pool != pool then true else !(decide (keyOf b.key = keyOf key))
    else false
  else false

/-- The effect lemma of `quota::other_lease`. -/
theorem other_lease_eq (b : server.Binding) (now_s : U64) (pool : Usize)
    (key : server.Key) (hw : server.Hardware)
    (hbk : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.quota.other_lease b now_s pool key hw = ok (otherLease b now_s pool key hw) := by
  unfold server.quota.other_lease otherLease
  rw [active_eq b now_s, bind_ok]
  cases activeAt b now_s.val with
  | false => simp
  | true =>
    simp only [↓reduceIte, same_hardware_eq, bind_ok]
    cases sameHardware b.hardware hw with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      by_cases hp : (b.pool != pool) = true
      · simp only [hp, ↓reduceIte]
      · have hpf : (b.pool != pool) = false := Bool.eq_false_iff.2 hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, same_key_eq b.key key hbk hk, bind_ok]
        cases decide (keyOf b.key = keyOf key) <;> rfl

end DhcpServerQuota

import FictionetEngineDhcp.Groups.Client_fire_ordinary
import FictionetEngineDhcp.Groups.Client_expire
import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import FictionetEngineDhcp.Groups.Client_begin_renewal
import DhcpEngine.Effect.Client.Timer

/-! # `Client::fire`, the one place proofs read it

`fire` runs the code of the due timer (`timerOf`): nothing when none is due
(`fire_eq_none`), else `fireBody` (`fire_eq_some`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The address `Client.fire` hands to an expiry. -/
def addrOf (c : Client B M V D W S OFFERS OUT) : U32 :=
  match c.lease with
  | none => 0#u32
  | some l => l.configuration.address

theorem fire_eq_none (entropy : E) (c : Client B M V D W S OFFERS OUT)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (ht : timerOf c = none) :
    Client.fire asRef cl inst EInst c entropy = ok (false, c) := by
  unfold Client.fire
  rw [timer_eq asRef cl inst c hs, ht, bind_ok]

/-- What `Client.fire` runs for the due timer `t`. -/
def fireBody (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer) :
    Result (Bool × Client B M V D W S OFFERS OUT) :=
  match t with
  | .Expire => do
    let c₁ ← Client.expire asRef cl inst EInst c entropy (addrOf c)
    ok (true, c₁)
  | .CandidateExpire => do
    let c₁ ← Client.restart asRef cl inst EInst c entropy 0#u64
    ok (true, c₁)
  | .Rebind => do
    let c₁ ← Client.begin_renewal asRef cl inst EInst c entropy true
    ok (true, c₁)
  | .Renew => do
    let c₁ ← Client.begin_renewal asRef cl inst EInst c entropy false
    ok (true, c₁)
  | t => Client.fire_ordinary asRef cl inst EInst c entropy t

theorem fire_eq_some (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (ht : timerOf c = some t) :
    Client.fire asRef cl inst EInst c entropy = fireBody asRef cl inst EInst entropy c t := by
  have htm := timer_eq asRef cl inst c hs
  rw [ht] at htm
  unfold Client.fire
  rw [htm, bind_ok]
  unfold fireBody addrOf
  cases hle : c.lease <;> (simp only [bind_ok]; cases t <;> simp [with_lease_self' c _ hle])

end DhcpClientTimers

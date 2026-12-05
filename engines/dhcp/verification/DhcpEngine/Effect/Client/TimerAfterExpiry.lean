import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Client.RetryTimer

/-! # `Client::timer_after_expiry`, the one place proofs read it

`timer_after_expiry` answers `afterOf`: the due timer once no expiry is due
(`timer_after_expiry_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The timers of a state with no expiry due and no lease under check
(`cand` false) or one (`cand` true): no retransmission while a lease is
checked. -/
def idleOf (c : Client B M V D W S OFFERS OUT) (cand : Bool) : Option Timer :=
  if cand then none else if rch c.now c.next_at then retryOf c else none

/-- `Client.timer_after_expiry`. -/
def afterOf (c : Client B M V D W S OFFERS OUT) (cand t2 t1 : Bool) : Option Timer :=
  match c.phase with
  | .Bound => if t1 then some .Renew else idleOf c cand
  | .Renewing => if t2 then some .Rebind else idleOf c cand
  | .Selecting =>
    if cand then none
    else if decide (c.offer_count > 0#usize) && rch c.now c.choose_at then some .Choose
    else if rch c.now c.next_at then retryOf c else none
  | _ => idleOf c cand

theorem timer_after_expiry_eq (c : Client B M V D W S OFFERS OUT) (cand t2 t1 : Bool)
    (hs : c.started_at.val + 60000 < 2 ^ 64) :
    Client.timer_after_expiry asRef cl inst c cand t2 t1 = ok (afterOf c cand t2 t1) := by
  have hr := retry_timer_eq asRef cl inst c hs
  unfold Client.timer_after_expiry afterOf idleOf
  cases hp : c.phase <;> cases cand <;> cases t1 <;> cases t2 <;>
    simp [reached_eq, hr, ite_ok]

end DhcpClientTimers

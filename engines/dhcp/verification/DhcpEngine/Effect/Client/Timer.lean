import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Client.TimerAfterExpiry

/-! # `Client::timer`, the one place proofs read it

`timer` answers `timerOf`: the due timer, expiry first (`timer_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The timers once the lease has not expired, `t2` and `t1` whether the
lease's T2 and T1 have come. -/
def candOf (c : Client B M V D W S OFFERS OUT) (t2 t1 : Bool) : Option Timer :=
  match c.candidate with
  | none => afterOf c false t2 t1
  | some l => if rch c.now l.expires then some .CandidateExpire else afterOf c true t2 t1

/-- `Client.timer` (`timerKind`): the due timer, expiry first. -/
def timerOf (c : Client B M V D W S OFFERS OUT) : Option Timer :=
  match c.lease with
  | none => candOf c false false
  | some l =>
    if rch c.now l.expires then some .Expire else candOf c (rch c.now l.t2) (rch c.now l.t1)

theorem with_candidate_self (c : Client B M V D W S OFFERS OUT) (o : Option (Lease B))
    (h : c.candidate = o) : { c with candidate := o } = c := by
  subst h; rfl

theorem with_lease_self' (c : Client B M V D W S OFFERS OUT) (o : Option (Lease B))
    (h : c.lease = o) : { c with lease := o } = c := by
  subst h; rfl

theorem timer_eq (c : Client B M V D W S OFFERS OUT)
    (hs : c.started_at.val + 60000 < 2 ^ 64) :
    Client.timer asRef cl inst c = ok (timerOf c) := by
  have ha : ∀ (c' : Client B M V D W S OFFERS OUT) cand t2 t1,
      c'.started_at.val + 60000 < 2 ^ 64 →
      Client.timer_after_expiry asRef cl inst c' cand t2 t1 = ok (afterOf c' cand t2 t1) :=
    fun c' cand t2 t1 h => timer_after_expiry_eq asRef cl inst c' cand t2 t1 h
  have hlc : ∀ l ca, c.lease = l → c.candidate = ca → { c with lease := l, candidate := ca } = c := by
    rintro l ca rfl rfl; rfl
  unfold Client.timer timerOf candOf
  cases hle : c.lease with
  | none =>
    cases hca : c.candidate with
    | none => simp [hlc _ _ hle hca, ha _ _ _ _ hs]
    | some l =>
      cases hx : rch c.now l.expires <;> simp [hlc _ _ hle hca, reached_eq, hx, ha _ _ _ _ hs]
  | some l =>
    cases hx : rch c.now l.expires
    · cases hca : c.candidate with
      | none => simp [hlc _ _ hle hca, reached_eq, hx, ha _ _ _ _ hs]
      | some l' =>
        cases hy : rch c.now l'.expires <;> simp [hlc _ _ hle hca, reached_eq, hx, hy, ha _ _ _ _ hs]
    · simp [reached_eq, hx]

end DhcpClientTimers

import DhcpEngine.Lemmas.Client.Stage
import Wakes

/-! # The DHCP client's timer and wake moment as plain functions

`Client.timer` (`timerKind`), `Client.wake` and `Client.fire` of the
translated client (`engines/dhcp/src/lib.rs`) never fail on a client whose
process start is far below `2^64`; their results are the plain functions
`timerOf` and `wakeOf` (`timer_eq`, `wake_eq`), and `fire` runs the code the
timer names (`fire_eq_none`, `fire_eq_some`). The stage contracts read the
pump through these. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpClientTimers

open DhcpClientView

section TimerOf

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A `bind` that answers `ok` ran its first part to `ok`. -/
theorem bind_ok_inv {α β : Type} (x : Result α) (f : α → Result β) (y : β)
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem ite_ok {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then (ok a : Result α) else ok b) = ok (if p then a else b) := by
  split <;> rfl

theorem moment_eq (t : Option U64) : moment t = ok t := by
  cases t <;> rfl

/-- `reached`: whether the moment `t` has come at `now`. -/
def rch (now : U64) (t : Option U64) : Bool :=
  match t with
  | none => false
  | some x => decide (x ≤ now)

theorem reached_eq (now : U64) (t : Option U64) : reached now t = ok (rch now t) := by
  cases t <;> rfl

theorem rch_iff (now : U64) (t : Option U64) :
    rch now t = true ↔ ∃ x, t = some x ∧ x.val ≤ now.val := by
  cases t with
  | none => simp [rch]
  | some x => simp [rch, UScalar.le_equiv]

/-- `Client.broadcast_tried`: whether this exchange has broadcast. -/
def triedOf (c : Client B M V D W S OFFERS OUT) : Bool :=
  c.known_tried ||
    (match c.phase with
     | .Requesting => decide (c.discover_destination = BROADCAST)
     | _ => c.config.known_server.isNone)

theorem broadcast_tried_eq (c : Client B M V D W S OFFERS OUT) :
    Client.broadcast_tried asRef cl inst c = ok (triedOf c) := by
  unfold Client.broadcast_tried triedOf
  cases hp : c.phase <;> cases hk : c.config.known_server <;> simp_all

/-- `Client.retry_timer`: the timer of a retransmission moment. -/
def retryOf (c : Client B M V D W S OFFERS OUT) : Option Timer :=
  match c.phase with
  | .Init | .InitReboot => some .Start
  | .Selecting | .Renewing | .Rebinding => some .Retry
  | .Requesting | .Rebooting =>
    if decide (c.config.request_attempts ≤ c.tries) && triedOf c then some .GiveUp
    else some .Retry
  | .Informing =>
    if (decide (c.tries ≥ 4#u64) || decide (c.started_at.val + 60000 ≤ c.now.val)) && triedOf c
    then some .GiveUp else some .Retry
  | .Bound | .Informed | .Stopped => none

theorem retry_or_give_up_eq (c : Client B M V D W S OFFERS OUT) :
    Client.retry_or_give_up asRef cl inst c =
      ok (if decide (c.config.request_attempts ≤ c.tries) && triedOf c then some .GiveUp
        else some .Retry) := by
  unfold Client.retry_or_give_up
  rw [broadcast_tried_eq, bind_ok, ite_ok]

theorem retry_timer_eq (c : Client B M V D W S OFFERS OUT)
    (hs : c.started_at.val + 60000 < 2 ^ 64) :
    Client.retry_timer asRef cl inst c = ok (retryOf c) := by
  unfold Client.retry_timer retryOf
  cases hp : c.phase <;> simp only [retry_or_give_up_eq, ite_ok]
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
    (U64.add_spec (x := c.started_at) (y := 60000#u64) (by scalar_tac))
  rw [hi, bind_ok, broadcast_tried_eq, bind_ok]
  have h6 : (60000#u64).val = 60000 := rfl
  have hle : (i ≤ c.now) ↔ c.started_at.val + 60000 ≤ c.now.val := by
    rw [UScalar.le_equiv]; omega
  by_cases h : c.started_at.val + 60000 ≤ c.now.val
  · simp [hle.2 h, h]
  · have : ¬ (i ≤ c.now) := fun h' => h (hle.1 h')
    simp [this, h]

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
  rcases c with ⟨now, next_at, choose_at, phase, xid, last_xid, entropy_index, tries, started_at,
    request_at, discover_secs, discover_destination, known_tried, discover_sent, reboot_rejected,
    inform_address, previous_address, offer_count, lease, candidate, chosen, remembered, releasing,
    release_ahead, offers, outputs, config, host_rows, fallback_broadcast, fallback_mask, index,
    arenas⟩
  unfold Client.timer timerOf candOf
  cases lease with
  | none =>
    cases candidate with
    | none => simp [ha _ _ _ _ hs]
    | some l =>
      cases hx : rch now l.expires <;> simp [reached_eq, hx, ha _ _ _ _ hs]
  | some l =>
    cases hx : rch now l.expires
    · cases candidate with
      | none => simp [reached_eq, hx, ha _ _ _ _ hs]
      | some l' =>
        cases hy : rch now l'.expires <;> simp [reached_eq, hx, hy, ha _ _ _ _ hs]
    · simp [reached_eq, hx]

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
  rcases c with ⟨now, next_at, choose_at, phase, xid, last_xid, entropy_index, tries, started_at,
    request_at, discover_secs, discover_destination, known_tried, discover_sent, reboot_rejected,
    inform_address, previous_address, offer_count, lease, candidate, chosen, remembered, releasing,
    release_ahead, offers, outputs, config, host_rows, fallback_broadcast, fallback_mask, index,
    arenas⟩
  unfold fireBody addrOf
  cases lease <;> simp only [bind_ok] <;> cases t <;> rfl

/-- `Client.fire_ordinary` with no room for an output fires nothing. -/
theorem fire_ordinary_full (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.output_room asRef cl inst c = ok false) :
    Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c) := by
  unfold Client.fire_ordinary
  rw [h, bind_ok]
  rfl

/-- The timers that fire whatever the queue holds. -/
def leaseKind : Timer → Bool
  | .Expire | .CandidateExpire | .Rebind | .Renew => true
  | _ => false

/-- A lease timer, once due, fires: `Client.fire` answers true or fails. -/
theorem fire_lease_true (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (t : Timer)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (ht : timerOf c = some t) (hk : leaseKind t = true)
    (b : Bool) (h : Client.fire asRef cl inst EInst c entropy = ok (b, c')) : b = true := by
  rw [fire_eq_some asRef cl inst EInst entropy c t hs ht] at h
  unfold fireBody at h
  cases t <;> simp only [leaseKind, Bool.false_eq_true] at hk <;>
    (obtain ⟨c₁, -, h⟩ := bind_ok_inv _ _ _ h
     simp only [Result.ok.injEq, Prod.mk.injEq] at h
     exact h.1.symm)

/-! ## The wake moment -/

/-- `Client.lease_wake`. -/
def leaseWakeOf (c : Client B M V D W S OFFERS OUT) : Option U64 :=
  match c.lease with
  | none => none
  | some l =>
    match c.phase with
    | .Bound => Machines.earliest (Machines.earliest l.expires l.t2) l.t1
    | .Renewing => Machines.earliest l.expires l.t2
    | _ => l.expires

/-- `Client.idle_wake`. -/
def idleWakeOf (c : Client B M V D W S OFFERS OUT) : Option U64 :=
  match c.phase with
  | .Selecting =>
    if c.offer_count > 0#usize then Machines.earliest c.choose_at c.next_at else c.next_at
  | .Bound | .Informed | .Stopped => none
  | _ => c.next_at

/-- `Client.wake`. -/
def wakeOf (c : Client B M V D W S OFFERS OUT) : Option U64 :=
  match c.candidate with
  | none => Machines.earliest (leaseWakeOf c) (idleWakeOf c)
  | some l => Machines.earliest (leaseWakeOf c) l.expires

theorem wake_eq (c : Client B M V D W S OFFERS OUT) :
    Client.wake asRef cl inst c = ok (wakeOf c) := by
  have he := Machines.earliest_spec
  have hlw : Client.lease_wake asRef cl inst c = ok (leaseWakeOf c) := by
    unfold Client.lease_wake leaseWakeOf
    cases c.lease with
    | none => rfl
    | some l => cases c.phase <;> simp [he, moment_eq]
  have hiw : Client.idle_wake asRef cl inst c = ok (idleWakeOf c) := by
    unfold Client.idle_wake idleWakeOf
    cases c.phase <;> simp [he, moment_eq]
    split <;> simp
  unfold Client.wake wakeOf
  rw [hlw, bind_ok]
  cases c.candidate with
  | none =>
    simp only [hiw, bind_ok, he]
    cases Machines.earliest (leaseWakeOf c) (idleWakeOf c) <;> rfl
  | some l =>
    simp only [bind_ok, he, moment_eq]
    cases Machines.earliest (leaseWakeOf c) l.expires <;> rfl

/-- A moment at or after an earlier one. -/
def Below (o : Option U64) (t : Nat) : Prop := ∃ w, o = some w ∧ w.val ≤ t

theorem below_left (a b : Option U64) (t : Nat) (h : Below a t) : Below (Machines.earliest a b) t := by
  obtain ⟨w, rfl, hw⟩ := h
  cases b with
  | none => exact ⟨w, rfl, hw⟩
  | some y =>
    by_cases hxy : w ≤ y
    · exact ⟨w, by simp [Machines.earliest, hxy], hw⟩
    · have : y.val < w.val := by
        have := (UScalar.le_equiv w y).not.1 hxy; omega
      exact ⟨y, by simp [Machines.earliest, hxy], by omega⟩

theorem below_right (a b : Option U64) (t : Nat) (h : Below b t) : Below (Machines.earliest a b) t := by
  obtain ⟨w, rfl, hw⟩ := h
  cases a with
  | none => exact ⟨w, rfl, hw⟩
  | some x =>
    by_cases hxy : x ≤ w
    · exact ⟨x, by simp [Machines.earliest, hxy], le_trans ((UScalar.le_equiv x w).1 hxy) hw⟩
    · exact ⟨w, by simp [Machines.earliest, hxy], hw⟩

theorem below_some (w : U64) : Below (some w) w.val := ⟨w, rfl, le_refl _⟩

/-- The deadlines the wake moment is at or before: T1 while BOUND, T2 while
BOUND or RENEWING, the lease's expiry, the expiry of a lease under check,
and the retransmission moment in a phase with one, with no lease under
check. -/
theorem wake_le_t1 (c : Client B M V D W S OFFERS OUT) (l : Lease B) (t : U64)
    (hl : c.lease = some l) (hp : c.phase = .Bound) (ht : l.t1 = some t) :
    Below (wakeOf c) t.val := by
  have : Below (leaseWakeOf c) t.val := by
    simp only [leaseWakeOf, hl, hp, ht]; exact below_right _ _ _ (below_some t)
  unfold wakeOf
  cases c.candidate <;> exact below_left _ _ _ this

theorem wake_le_t2 (c : Client B M V D W S OFFERS OUT) (l : Lease B) (t : U64)
    (hl : c.lease = some l) (hp : c.phase = .Renewing) (ht : l.t2 = some t) :
    Below (wakeOf c) t.val := by
  have : Below (leaseWakeOf c) t.val := by
    simp only [leaseWakeOf, hl, hp, ht]; exact below_right _ _ _ (below_some t)
  unfold wakeOf
  cases c.candidate <;> exact below_left _ _ _ this

theorem wake_le_expiry (c : Client B M V D W S OFFERS OUT) (l : Lease B) (t : U64)
    (hl : c.lease = some l) (ht : l.expires = some t) :
    Below (wakeOf c) t.val := by
  have : Below (leaseWakeOf c) t.val := by
    cases hp : c.phase <;> simp only [leaseWakeOf, hl, hp, ht] <;> first
      | exact below_some t
      | exact below_left _ _ _ (below_some t)
      | exact below_left _ _ _ (below_left _ _ _ (below_some t))
  unfold wakeOf
  cases c.candidate <;> exact below_left _ _ _ this

theorem wake_le_candidate (c : Client B M V D W S OFFERS OUT) (l : Lease B) (t : U64)
    (hc : c.candidate = some l) (ht : l.expires = some t) :
    Below (wakeOf c) t.val := by
  simp only [wakeOf, hc, ht]; exact below_right _ _ _ (below_some t)

theorem wake_le_next (c : Client B M V D W S OFFERS OUT) (t : U64)
    (hc : c.candidate = none) (hn : c.next_at = some t)
    (hp : c.phase ≠ .Bound ∧ c.phase ≠ .Informed ∧ c.phase ≠ .Stopped) :
    Below (wakeOf c) t.val := by
  have : Below (idleWakeOf c) t.val := by
    cases hph : c.phase <;> rw [hph] at hp <;> simp only [ne_eq, not_true_eq_false, and_false,
      false_and] at hp <;> simp only [idleWakeOf, hph, hn] <;>
      first
      | exact below_some t
      | (split
         · exact below_right _ _ _ (below_some t)
         · exact below_some t)
  simp only [wakeOf, hc]; exact below_right _ _ _ this

end TimerOf

end DhcpClientTimers

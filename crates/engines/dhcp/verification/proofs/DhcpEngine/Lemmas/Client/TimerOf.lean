import DhcpEngine.Lemmas.Client.Stage
import DhcpEngine.Effect.Client.FireOrdinary
import DhcpEngine.Effect.Client.FireTimer
import DhcpEngine.Effect.Client.Wake
import Wakes

/-! # The DHCP client's timer and wake moment as plain functions

`Client.timer` (`timerKind`), `Client.wake` and `Client.fire` of the
translated client (`crates/engines/dhcp/src/lib.rs`) never fail on a client whose
process start is far below `2^64`; their results are the plain functions
`timerOf` and `wakeOf` (`timer_eq`, `wake_eq`), and `fire` runs the code the
timer names (`fire_eq_none`, `fire_eq_some`). The stage contracts read the
pump through these. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpClientTimers

open DhcpClientView

section TimerOf

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A `bind` that answers `ok` ran its first part to `ok`. -/
theorem bind_ok_inv {α β : Type} (x : Result α) (f : α → Result β) (y : β)
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The timers that fire whatever the queue holds. -/
def leaseKind : Timer → Bool
  | .Expire | .CandidateExpire | .Rebind | .Renew => true
  | _ => false

/-- A lease timer, once due, fires: `Client.fire` answers true or fails. -/
theorem fire_lease_true (entropy : E) (c c' : Client B M O Q V W S) (t : Timer)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (ht : timerOf c = some t) (hk : leaseKind t = true)
    (b : Bool) (h : Client.fire asRef cl inst EInst c entropy = ok (b, c')) : b = true := by
  rw [fire_eq_some asRef cl inst EInst entropy c t hs ht] at h
  unfold fireBody at h
  cases t <;> simp only [leaseKind, Bool.false_eq_true] at hk <;>
    (obtain ⟨c₁, -, h⟩ := bind_ok_inv _ _ _ h
     simp only [Result.ok.injEq, Prod.mk.injEq] at h
     exact h.1.symm)

/-! ## The wake moment -/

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
theorem wake_le_t1 (c : Client B M O Q V W S) (l : Lease B) (t : U64)
    (hl : c.lease = some l) (hp : c.phase = .Bound) (ht : l.t1 = some t) :
    Below (wakeOf c) t.val := by
  have : Below (leaseWakeOf c) t.val := by
    simp only [leaseWakeOf, hl, hp, ht]; exact below_right _ _ _ (below_some t)
  unfold wakeOf
  cases c.candidate <;> exact below_left _ _ _ this

theorem wake_le_t2 (c : Client B M O Q V W S) (l : Lease B) (t : U64)
    (hl : c.lease = some l) (hp : c.phase = .Renewing) (ht : l.t2 = some t) :
    Below (wakeOf c) t.val := by
  have : Below (leaseWakeOf c) t.val := by
    simp only [leaseWakeOf, hl, hp, ht]; exact below_right _ _ _ (below_some t)
  unfold wakeOf
  cases c.candidate <;> exact below_left _ _ _ this

theorem wake_le_expiry (c : Client B M O Q V W S) (l : Lease B) (t : U64)
    (hl : c.lease = some l) (ht : l.expires = some t) :
    Below (wakeOf c) t.val := by
  have : Below (leaseWakeOf c) t.val := by
    cases hp : c.phase <;> simp only [leaseWakeOf, hl, hp, ht] <;> first
      | exact below_some t
      | exact below_left _ _ _ (below_some t)
      | exact below_left _ _ _ (below_left _ _ _ (below_some t))
  unfold wakeOf
  cases c.candidate <;> exact below_left _ _ _ this

theorem wake_le_candidate (c : Client B M O Q V W S) (l : Lease B) (t : U64)
    (hc : c.candidate = some l) (ht : l.expires = some t) :
    Below (wakeOf c) t.val := by
  simp only [wakeOf, hc, ht]; exact below_right _ _ _ (below_some t)

theorem wake_le_next (c : Client B M O Q V W S) (t : U64)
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

theorem wake_le_window (c : Client B M O Q V W S) (t : U64) (hc : c.candidate = none)
    (hp : c.phase = .Selecting) (offers : 0 < c.offer_count.val) (hw : c.choose_at = some t) :
    Below (wakeOf c) t.val := by
  have offers : c.offer_count > 0#usize := (UScalar.lt_equiv _ _).2 offers
  simp only [wakeOf, hc, idleWakeOf, hp, offers, ↓reduceIte, hw]
  exact below_right _ _ _ (below_left _ _ _ (below_some t))

end TimerOf

end DhcpClientTimers

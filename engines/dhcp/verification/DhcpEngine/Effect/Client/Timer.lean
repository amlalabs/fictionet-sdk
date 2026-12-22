import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.TimerAfterExpiry
import FictionetEngineDhcp.Groups.Client_timer
import FictionetEngineDhcp.Groups.Client_timer_after_expiry

/-! # `Client::timer`, the one place proofs read it

Form: one equation over the whole result (`timer_step`), stated with
`timer_after_expiry`'s call (`timerR`), and the equation lemma it gives once
the retransmission deadline fits (`timer_eq`, `timerOf`): the due timer,
expiry first. `timer_step` is the only proof that unfolds `Client.timer`. -/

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

/-- The timers once the lease has not expired, stated with
`timer_after_expiry`'s call. -/
def candR (c : Client B M V D W S OFFERS OUT) (t2 t1 : Bool) : Result (Option Timer) :=
  match c.candidate with
  | none => Client.timer_after_expiry asRef cl inst c false t2 t1
  | some l =>
    if rch c.now l.expires then ok (some .CandidateExpire)
    else Client.timer_after_expiry asRef cl inst c true t2 t1

/-- `Client.timer`, stated with `timer_after_expiry`'s call: expiry first. -/
def timerR (c : Client B M V D W S OFFERS OUT) : Result (Option Timer) :=
  match c.lease with
  | none => candR asRef cl inst c false false
  | some l =>
    if rch c.now l.expires then ok (some .Expire)
    else candR asRef cl inst c (rch c.now l.t2) (rch c.now l.t1)

/-- The effect lemma of `Client::timer`, over the whole result. -/
theorem timer_step (c : Client B M V D W S OFFERS OUT) :
    Client.timer asRef cl inst c = timerR asRef cl inst c := by
  have hlc : ∀ l ca, c.lease = l → c.candidate = ca → { c with lease := l, candidate := ca } = c := by
    rintro l ca rfl rfl; rfl
  unfold Client.timer timerR candR
  cases hle : c.lease with
  | none =>
    cases hca : c.candidate with
    | none => simp [hlc _ _ hle hca]
    | some l => cases hx : rch c.now l.expires <;> simp [hlc _ _ hle hca, reached_eq, hx]
  | some l =>
    cases hx : rch c.now l.expires
    · cases hca : c.candidate with
      | none => simp [hlc _ _ hle hca, reached_eq, hx]
      | some l' =>
        cases hy : rch c.now l'.expires <;> simp [hlc _ _ hle hca, reached_eq, hx, hy]
    · simp [reached_eq, hx]

theorem timer_eq (c : Client B M V D W S OFFERS OUT)
    (hs : c.started_at.val + 60000 < 2 ^ 64) :
    Client.timer asRef cl inst c = ok (timerOf c) := by
  have ha : ∀ cand t2 t1,
      Client.timer_after_expiry asRef cl inst c cand t2 t1 = ok (afterOf c cand t2 t1) :=
    fun cand t2 t1 => timer_after_expiry_eq asRef cl inst c cand t2 t1 hs
  rw [timer_step]
  unfold timerR candR timerOf candOf
  cases hle : c.lease with
  | none =>
    cases hca : c.candidate with
    | none => simp [ha]
    | some l => cases hx : rch c.now l.expires <;> simp [hx, ha]
  | some l =>
    cases hx : rch c.now l.expires
    · cases hca : c.candidate with
      | none => simp [hx, ha]
      | some l' => cases hy : rch c.now l'.expires <;> simp [hx, hy, ha]
    · simp [hx]

end DhcpClientTimers

namespace DhcpClientStart

section Moved_9289

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A start, a choice or a give-up that `Client.timer` names is the one
`Client.timer_after_expiry` names, with no lease under check. -/
theorem timer_ordinary (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.timer asRef cl inst c = ok (some t)) (ht : t = .Start ∨ t = .Choose ∨ t = .GiveUp) :
    c.candidate = none ∧ ∃ b2 b1, Client.timer_after_expiry asRef cl inst c false b2 b1 =
      ok (some t) := by
  unfold Client.timer at h
  obtain ⟨⟨b, b2, b1⟩, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  cases b with
  | true =>
    rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at h
    subst h
    rcases ht with h | h | h <;> cases h
  | false =>
    rw [ite_eq_right (by simp)] at h
    cases hc : c.candidate with
    | none =>
      rw [hc] at h
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨rfl, b2, b1, ?_⟩
      have hself : { c with candidate := (none : Option (Lease B)) } = c := by
        rw [← hc]
      rw [hself] at h
      exact h
    | some l =>
      rw [hc] at h
      simp only [reached_eq, bind_ok, uncurry_apply_pair] at h
      split at h
      · rw [Result.ok.injEq, Option.some.injEq] at h
        subst h
        rcases ht with h | h | h <;> cases h
      · have hself : { c with candidate := some l } = c := by rw [← hc]
        rw [hself] at h
        have := (timer_after_expiry_spec asRef cl inst c true b2 b1 t h ht).1
        cases this

end Moved_9289

end DhcpClientStart

namespace DhcpClientStageRenew

section Moved_4556

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The lease facts `Client.timer` reads. -/
structure LeaseRead (c : Client B M V D W S OFFERS OUT) (expired t2 t1 : Bool) : Prop where
  none_case : c.lease = none → expired = false ∧ t2 = false ∧ t1 = false
  some_case : ∀ l, c.lease = some l →
    expired = reachedB c.now l.expires ∧ t2 = reachedB c.now l.t2 ∧ t1 = reachedB c.now l.t1

/-- `Client.timer` reads the lease, then (unless it expired) the lease under
check, then hands the rest to `Client.timer_after_expiry`. -/
theorem timer_split (c : Client B M V D W S OFFERS OUT) (r : Option Timer)
    (h : Client.timer asRef cl inst c = ok r) :
    ∃ expired t2 t1, LeaseRead c expired t2 t1 ∧
      (expired = true → r = some .Expire) ∧
      (expired = false →
        (∀ l, c.candidate = some l → reachedB c.now l.expires = true → r = some .CandidateExpire) ∧
        (∀ l, c.candidate = some l → reachedB c.now l.expires = false →
          Client.timer_after_expiry asRef cl inst c true t2 t1 = ok r) ∧
        (c.candidate = none → Client.timer_after_expiry asRef cl inst c false t2 t1 = ok r)) := by
  unfold Client.timer at h
  obtain ⟨⟨expired, t2, t1⟩, hlt, h⟩ := DhcpEffect.bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  have hread : LeaseRead c expired t2 t1 := by
    constructor
    · intro hl
      rw [hl] at hlt
      simp only [Result.ok.injEq, Prod.mk.injEq] at hlt
      exact ⟨hlt.1.symm, hlt.2.1.symm, hlt.2.2.symm⟩
    · intro l hl
      rw [hl] at hlt
      simp only [reached_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hlt
      exact ⟨hlt.1.symm, hlt.2.1.symm, hlt.2.2.symm⟩
  refine ⟨expired, t2, t1, ⟨hread, ?_, ?_⟩⟩
  · intro he
    subst he
    simp only [↓reduceIte, Result.ok.injEq] at h
    exact h.symm
  · intro he
    subst he
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨o, cand, cexp⟩, hct, h⟩ := DhcpEffect.bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    refine ⟨?_, ?_, ?_⟩
    · intro l hc hx
      rw [hc] at hct
      simp only [reached_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hct
      obtain ⟨-, -, rfl⟩ := hct
      simp only [hx, ↓reduceIte, Result.ok.injEq] at h
      exact h.symm
    · intro l hc hx
      rw [hc] at hct
      simp only [reached_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hct
      obtain ⟨rfl, rfl, rfl⟩ := hct
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      rw [show ({ c with candidate := some l } : Client B M V D W S OFFERS OUT) = c by
        rw [← hc]] at h
      exact h
    · intro hc
      rw [hc] at hct
      simp only [Result.ok.injEq, Prod.mk.injEq] at hct
      obtain ⟨rfl, rfl, rfl⟩ := hct
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [show ({ c with candidate := none } : Client B M V D W S OFFERS OUT) = c by
        rw [← hc]] at h
      exact h

end Moved_4556

end DhcpClientStageRenew

namespace DhcpClientView

section Moved_410

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- No timer is due for a client with no lease, no lease under check, not
collecting offers, whose retransmission moment (if any) is ahead. -/
theorem timer_none_of (c : Client B M V D W S OFFERS OUT)
    (hl : c.lease = none) (hc : c.candidate = none) (hp : c.phase ≠ .Selecting)
    (hn : ∀ t, c.next_at = some t → c.now.val < t.val) :
    Client.timer asRef cl inst c = ok none := by
  have hr : DhcpClientTimers.rch c.now c.next_at = false := by
    cases h : c.next_at with
    | none => rfl
    | some t =>
      have := hn t h
      have hnle : ¬ (t ≤ c.now) := fun h' => by
        have := (UScalar.le_equiv _ _).1 h'; omega
      simp [DhcpClientTimers.rch, hnle]
  rw [DhcpClientTimers.timer_step]
  simp only [DhcpClientTimers.timerR, DhcpClientTimers.candR, hl, hc]
  rw [DhcpClientTimers.timer_after_expiry_step]
  unfold DhcpClientTimers.afterR DhcpClientTimers.idleR
  cases hph : c.phase <;> simp_all

end Moved_410

end DhcpClientView

namespace DhcpClientView

section Moved_7599

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A stopped client with no lease, no lease under check and nothing to
retransmit has no timer due. -/
theorem stopped_timer_none (c : Client B M V D W S OFFERS OUT) (hp : c.phase = .Stopped)
    (hl : c.lease = none) (hc : c.candidate = none) (hn : c.next_at = none) :
    Client.timer asRef cl inst c = ok none := by
  rw [DhcpClientTimers.timer_step]
  simp only [DhcpClientTimers.timerR, DhcpClientTimers.candR, hl, hc]
  rw [DhcpClientTimers.timer_after_expiry_step]
  simp [DhcpClientTimers.afterR, DhcpClientTimers.idleR, hp, hn, DhcpClientTimers.rch]

end Moved_7599

end DhcpClientView

import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.RetryTimer
import FictionetEngineDhcp.Groups.Client_retry_timer
import FictionetEngineDhcp.Groups.Client_timer
import FictionetEngineDhcp.Groups.Client_timer_after_expiry

/-! # `Client::timer_after_expiry`, the one place proofs read it

Form: one equation over the whole result (`timer_after_expiry_step`), stated
with `retry_timer`'s call (`afterR`), and the equation lemma it gives once
`retry_timer` answers (`timer_after_expiry_eq`, `afterOf`): the due timer
once no expiry is due. -/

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

/-- The timers of a state with no expiry due, stated with `retry_timer`'s
call: none while a lease is checked, else the retransmission timer once its
moment has come. -/
def idleR (c : Client B M V D W S OFFERS OUT) (cand : Bool) : Result (Option Timer) :=
  if cand then ok none
  else if rch c.now c.next_at then Client.retry_timer asRef cl inst c else ok none

/-- `Client.timer_after_expiry`, stated with `retry_timer`'s call. -/
def afterR (c : Client B M V D W S OFFERS OUT) (cand t2 t1 : Bool) : Result (Option Timer) :=
  match c.phase with
  | .Bound => if t1 then ok (some .Renew) else idleR asRef cl inst c cand
  | .Renewing => if t2 then ok (some .Rebind) else idleR asRef cl inst c cand
  | .Selecting =>
    if cand then ok none
    else if decide (c.offer_count > 0#usize) && rch c.now c.choose_at then ok (some .Choose)
    else if rch c.now c.next_at then Client.retry_timer asRef cl inst c else ok none
  | _ => idleR asRef cl inst c cand

/-- The effect lemma of `Client::timer_after_expiry`, over the whole result. -/
theorem timer_after_expiry_step (c : Client B M V D W S OFFERS OUT) (cand t2 t1 : Bool) :
    Client.timer_after_expiry asRef cl inst c cand t2 t1 = afterR asRef cl inst c cand t2 t1 := by
  unfold Client.timer_after_expiry afterR idleR
  cases hp : c.phase <;> cases cand <;> cases t1 <;> cases t2 <;> simp [reached_eq]

theorem timer_after_expiry_eq (c : Client B M V D W S OFFERS OUT) (cand t2 t1 : Bool)
    (hs : c.started_at.val + 60000 < 2 ^ 64) :
    Client.timer_after_expiry asRef cl inst c cand t2 t1 = ok (afterOf c cand t2 t1) := by
  have hr := retry_timer_eq asRef cl inst c hs
  rw [timer_after_expiry_step]
  unfold afterR afterOf idleR idleOf
  cases hp : c.phase <;> cases cand <;> cases t1 <;> cases t2 <;> simp [hr, ite_ok]

end DhcpClientTimers

namespace DhcpClientStart

section Moved_1432

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The timer `Client.timer_after_expiry` names: a start, a choice or a
give-up only with no lease under check; a choice only in SELECTING with an
offer once the collection window has closed; a start or a give-up only once
the retransmission moment has come, as `Client.retry_timer` names it. -/
theorem timer_after_expiry_spec (c : Client B M V D W S OFFERS OUT) (cand b2 b1 : Bool)
    (t : Timer) (h : Client.timer_after_expiry asRef cl inst c cand b2 b1 = ok (some t))
    (ht : t = .Start ∨ t = .Choose ∨ t = .GiveUp) :
    cand = false ∧
      ((t = .Choose ∧ c.phase = .Selecting ∧ 0 < c.offer_count.val ∧
          ∃ x, c.choose_at = some x ∧ x.val ≤ c.now.val) ∨
        ((t = .Start ∨ t = .GiveUp) ∧ (∃ x, c.next_at = some x ∧ x.val ≤ c.now.val) ∧
          Client.retry_timer asRef cl inst c = ok (some t))) := by
  unfold Client.timer_after_expiry at h
  simp only [reached_eq, bind_ok] at h
  have hnext : ∀ h' : reachedB c.now c.next_at = true,
      ∃ x, c.next_at = some x ∧ x.val ≤ c.now.val := reachedB_true c.now c.next_at
  cases hp : c.phase <;> rw [hp] at h <;> dsimp only at h
  case Selecting =>
    cases cand
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hc
        rw [Result.ok.injEq, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨x, hx, hxv⟩ := reachedB_true c.now c.choose_at hc.2
        exact ⟨rfl, Or.inl ⟨rfl, rfl, (UScalar.lt_equiv _ _).1 hc.1, ⟨x, hx, hxv⟩⟩⟩
      · split at h
        · rename_i _ hn
          rcases ht with rfl | rfl | rfl
          · exact ⟨rfl, Or.inr ⟨Or.inl rfl, hnext hn, h⟩⟩
          · exact absurd rfl ((retry_timer_spec asRef cl inst c _ h).2.2)
          · exact ⟨rfl, Or.inr ⟨Or.inr rfl, hnext hn, h⟩⟩
        · simp at h
    · simp at h
  case Bound | Renewing =>
    split at h
    · rw [Result.ok.injEq, Option.some.injEq] at h
      subst h
      rcases ht with h | h | h <;> cases h
    · cases cand
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i _ hn
          have hr := retry_timer_spec asRef cl inst c _ h
          rcases ht with rfl | rfl | rfl
          · exact absurd (hr.1 rfl) (by rw [hp]; simp)
          · exact absurd rfl hr.2.2
          · rcases hr.2.1 rfl with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [hp] at h1 <;> simp at h1
        · simp at h
      · simp at h
  all_goals
    cases cand
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hn
        have hr := retry_timer_spec asRef cl inst c _ h
        rcases ht with rfl | rfl | rfl
        · exact ⟨rfl, Or.inr ⟨Or.inl rfl, hnext hn, h⟩⟩
        · exact absurd rfl hr.2.2
        · exact ⟨rfl, Or.inr ⟨Or.inr rfl, hnext hn, h⟩⟩
      · simp at h
    · simp at h

end Moved_1432

end DhcpClientStart

namespace DhcpClientStageRenew

section Moved_7742

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A phase whose timer is only the retransmission moment, once no lease is
under check and the moment has come, answers `Client.retry_timer`. -/
theorem plain_branch (c : Client B M V D W S OFFERS OUT) (cand : Bool) (o : Option Timer)
    (ho : o ≠ none)
    (h : (if cand = true then ok none else do
          let b ← reached c.now c.next_at
          if b = true then Client.retry_timer asRef cl inst c else ok none) = ok o) :
    cand = false ∧ reachedB c.now c.next_at = true ∧ Client.retry_timer asRef cl inst c = ok o := by
  split at h
  · exact absurd (DhcpEffect.ok_inj h).symm ho
  · rename_i hc
    obtain ⟨b, hb, h⟩ := DhcpEffect.bind_eq_ok.mp h
    rw [reached_eq, Result.ok.injEq] at hb
    subst hb
    split at h
    · rename_i hb
      exact ⟨by simpa using hc, hb, h⟩
    · exact absurd (DhcpEffect.ok_inj h).symm ho

/-- SELECTING's timers: the choice once an offer is held and the collection
time has come, else the retransmission moment. -/
theorem selecting_branch (c : Client B M V D W S OFFERS OUT) (cand : Bool) (o : Option Timer)
    (ho : o ≠ none) (hch : o ≠ some .Choose)
    (h : (if cand = true then ok none else do
          let b ← reached c.now c.choose_at
          if (c.offer_count > 0#usize && b) = true then ok (some Timer.Choose) else do
            let b1 ← reached c.now c.next_at
            if b1 = true then Client.retry_timer asRef cl inst c else ok none) = ok o) :
    cand = false ∧ reachedB c.now c.next_at = true ∧ Client.retry_timer asRef cl inst c = ok o := by
  split at h
  · exact absurd (DhcpEffect.ok_inj h).symm ho
  · rename_i hc
    obtain ⟨b, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
    split at h
    · exact absurd (DhcpEffect.ok_inj h).symm hch
    · obtain ⟨b1, hb1, h⟩ := DhcpEffect.bind_eq_ok.mp h
      rw [reached_eq, Result.ok.injEq] at hb1
      subst hb1
      split at h
      · rename_i hb
        exact ⟨by simpa using hc, hb, h⟩
      · exact absurd (DhcpEffect.ok_inj h).symm ho

/-- What `Client.timer_after_expiry` answering `t` (not a choice) says: T1 in
BOUND, T2 in RENEWING, else no lease under check, the retransmission moment
come, and `Client.retry_timer`'s answer. -/
theorem tae_cases (c : Client B M V D W S OFFERS OUT) (cand t2 t1 : Bool) (t : Timer)
    (hch : t ≠ .Choose)
    (h : Client.timer_after_expiry asRef cl inst c cand t2 t1 = ok (some t)) :
    (c.phase = .Bound ∧ t1 = true ∧ t = .Renew) ∨
    (c.phase = .Renewing ∧ t2 = true ∧ t = .Rebind) ∨
    ((c.phase = .Bound → t1 = false) ∧ (c.phase = .Renewing → t2 = false) ∧
      cand = false ∧ reachedB c.now c.next_at = true ∧
      Client.retry_timer asRef cl inst c = ok (some t)) := by
  have hne : (some t : Option Timer) ≠ none := by simp
  have hch' : (some t : Option Timer) ≠ some .Choose := by simpa using hch
  unfold Client.timer_after_expiry at h
  cases hp : c.phase <;> simp only [hp] at h
  case Bound =>
    split at h
    · rename_i h1
      exact Or.inl ⟨rfl, h1, (Option.some.inj (DhcpEffect.ok_inj h)).symm⟩
    · rename_i h1
      obtain ⟨h2, h3, h4⟩ := plain_branch asRef cl inst c cand _ hne h
      exact Or.inr (Or.inr ⟨(fun _ => by simpa using h1), nofun, h2, ⟨h3, h4⟩⟩)
  case Renewing =>
    split at h
    · rename_i h1
      exact Or.inr (Or.inl ⟨rfl, h1, (Option.some.inj (DhcpEffect.ok_inj h)).symm⟩)
    · rename_i h1
      obtain ⟨h2, h3, h4⟩ := plain_branch asRef cl inst c cand _ hne h
      exact Or.inr (Or.inr ⟨nofun, (fun _ => by simpa using h1), h2, ⟨h3, h4⟩⟩)
  case Selecting =>
    obtain ⟨h2, h3, h4⟩ := selecting_branch asRef cl inst c cand _ hne hch' h
    exact Or.inr (Or.inr ⟨nofun, nofun, h2, ⟨h3, h4⟩⟩)
  all_goals
    obtain ⟨h2, h3, h4⟩ := plain_branch asRef cl inst c cand _ hne h
    exact Or.inr (Or.inr ⟨nofun, nofun, h2, ⟨h3, h4⟩⟩)

end Moved_7742

end DhcpClientStageRenew

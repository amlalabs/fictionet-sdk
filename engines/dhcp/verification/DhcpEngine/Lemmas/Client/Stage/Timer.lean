import DhcpEngine.Lemmas.Client.Stage
import DhcpEngine.Lemmas.Client.Run.Step

/-! # Which timer the client fires, read back from `Client.timer`

`Client.timer` (`engines/dhcp/src/lib.rs`) names the due timer, expiry
first. The facts below read a named timer back into the state that named
it: a start comes only from INIT or INIT-REBOOT at the retransmission
moment, a choice only from SELECTING with an offer at the end of the
collection window, a give-up only from REQUESTING, REBOOTING or INFORMING at
the retransmission moment once the exchange has broadcast. None comes with
a lease under check. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientView (bind_eq_ok)

namespace DhcpClientStart

/-- Whether the moment `t` has come at `now` (`reached`). -/
def reachedB (now : U64) (t : Option U64) : Bool :=
  match t with
  | none => false
  | some t => decide (t ≤ now)

theorem reached_eq (now : U64) (t : Option U64) : reached now t = ok (reachedB now t) := by
  rw [DhcpEngineClient.reached_spec]; rfl

theorem reachedB_true (now : U64) (t : Option U64) (h : reachedB now t = true) :
    ∃ x, t = some x ∧ x.val ≤ now.val := by
  cases t with
  | none => simp [reachedB] at h
  | some x =>
    simp only [reachedB, decide_eq_true_eq] at h
    exact ⟨x, rfl, (UScalar.le_equiv _ _).1 h⟩

section Timer

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.retry_or_give_up` names a give-up once the configured attempts
are made and the exchange has broadcast, else a retransmission. -/
theorem retry_or_give_up_spec (c : Client B M V D W S OFFERS OUT) (o : Option Timer)
    (h : Client.retry_or_give_up asRef cl inst c = ok o) :
    o = some .Retry ∨
      (o = some .GiveUp ∧ c.config.request_attempts.val ≤ c.tries.val ∧
        Client.broadcast_tried asRef cl inst c = ok true) := by
  unfold Client.retry_or_give_up at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
  by_cases hc : (c.config.request_attempts <= c.tries) && b
  · rw [ite_eq_left hc, Result.ok.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    right
    refine ⟨h.symm, (UScalar.le_equiv _ _).1 hc.1, ?_⟩
    rw [hb, hc.2]
  · rw [ite_eq_right hc, Result.ok.injEq] at h
    exact Or.inl h.symm

/-- The timer `Client.retry_timer` names in each phase: a start in INIT and
INIT-REBOOT, a give-up only in REQUESTING, REBOOTING and INFORMING. -/
theorem retry_timer_spec (c : Client B M V D W S OFFERS OUT) (o : Option Timer)
    (h : Client.retry_timer asRef cl inst c = ok o) :
    (o = some .Start → c.phase = .Init ∨ c.phase = .InitReboot) ∧
      (o = some .GiveUp →
        ((c.phase = .Requesting ∨ c.phase = .Rebooting) ∧
          c.config.request_attempts.val ≤ c.tries.val ∧
          Client.broadcast_tried asRef cl inst c = ok true) ∨
        (c.phase = .Informing ∧ Client.broadcast_tried asRef cl inst c = ok true)) ∧
      o ≠ some .Choose := by
  unfold Client.retry_timer at h
  cases hp : c.phase <;> rw [hp] at h
  case Requesting | Rebooting =>
    rcases retry_or_give_up_spec asRef cl inst c o h with rfl | ⟨rfl, ha, hb⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), (fun _ => Or.inl ⟨by simp, ha, hb⟩), (fun h => by cases h)⟩
  case Informing =>
    obtain ⟨i, -, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
    split at h
    · rename_i hc
      rw [Result.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨(fun h => by cases h), (fun _ => Or.inr ⟨rfl, by rw [hb, hc.2]⟩), (fun h => by cases h)⟩
    · rw [Result.ok.injEq] at h
      subst h
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  all_goals
    rw [Result.ok.injEq] at h
    subst h
    simp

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

/-- A start, a choice or a give-up that `Client.timer` names is the one
`Client.timer_after_expiry` names, with no lease under check. -/
theorem timer_ordinary (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.timer asRef cl inst c = ok (some t)) (ht : t = .Start ∨ t = .Choose ∨ t = .GiveUp) :
    c.candidate = none ∧ ∃ b2 b1, Client.timer_after_expiry asRef cl inst c false b2 b1 =
      ok (some t) := by
  unfold Client.timer at h
  obtain ⟨⟨b, b2, b1⟩, -, h⟩ := bind_eq_ok _ _ _ h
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

/-- A start is named only in INIT or INIT-REBOOT, with no lease under check,
once the retransmission moment has come. -/
theorem timer_start (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Start)) :
    (c.phase = .Init ∨ c.phase = .InitReboot) ∧ c.candidate = none ∧
      ∃ x, c.next_at = some x ∧ x.val ≤ c.now.val := by
  obtain ⟨hc, b2, b1, h⟩ := timer_ordinary asRef cl inst c .Start h (Or.inl rfl)
  rcases (timer_after_expiry_spec asRef cl inst c false b2 b1 .Start h (Or.inl rfl)).2 with
    ⟨h1, -⟩ | ⟨-, hn, hr⟩
  · cases h1
  · exact ⟨(retry_timer_spec asRef cl inst c _ hr).1 rfl, hc, hn⟩

/-- A choice is named only in SELECTING with an offer, with no lease under
check, once the collection window has closed. -/
theorem timer_choose (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Choose)) :
    c.phase = .Selecting ∧ c.candidate = none ∧ 0 < c.offer_count.val ∧
      ∃ x, c.choose_at = some x ∧ x.val ≤ c.now.val := by
  obtain ⟨hc, b2, b1, h⟩ := timer_ordinary asRef cl inst c .Choose h (Or.inr (Or.inl rfl))
  rcases (timer_after_expiry_spec asRef cl inst c false b2 b1 .Choose h (Or.inr (Or.inl rfl))).2
    with ⟨-, hp, ho, hx⟩ | ⟨h1, -⟩
  · exact ⟨hp, hc, ho, hx⟩
  · rcases h1 with h1 | h1 <;> cases h1

/-- A give-up is named only in REQUESTING or REBOOTING once the configured
attempts are made, or in INFORMING, with no lease under check, at the
retransmission moment, once the exchange has broadcast. -/
theorem timer_give_up (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .GiveUp)) :
    c.candidate = none ∧ (∃ x, c.next_at = some x ∧ x.val ≤ c.now.val) ∧
      Client.broadcast_tried asRef cl inst c = ok true ∧
      ((c.phase = .Requesting ∨ c.phase = .Rebooting) ∨ c.phase = .Informing) := by
  obtain ⟨hc, b2, b1, h⟩ := timer_ordinary asRef cl inst c .GiveUp h (Or.inr (Or.inr rfl))
  rcases (timer_after_expiry_spec asRef cl inst c false b2 b1 .GiveUp h
    (Or.inr (Or.inr rfl))).2 with ⟨h1, -⟩ | ⟨-, hn, hr⟩
  · cases h1
  · rcases (retry_timer_spec asRef cl inst c _ hr).2.1 rfl with ⟨hp, -, hb⟩ | ⟨hp, hb⟩
    · exact ⟨hc, hn, hb, Or.inl hp⟩
    · exact ⟨hc, hn, hb, Or.inr hp⟩

/-- `Client.fire` on a start, a choice or a give-up is `Client.fire_ordinary`. -/
theorem fire_ordinary_of (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.timer asRef cl inst c = ok (some t)) (ht : t = .Start ∨ t = .Choose ∨ t = .GiveUp) :
    Client.fire asRef cl inst EInst c entropy =
      Client.fire_ordinary asRef cl inst EInst c entropy t := by
  unfold Client.fire
  rw [h, bind_ok]
  have key : ∀ o : Option (Lease B), o = c.lease → { c with lease := o } = c :=
    fun o ho => by subst ho; rfl
  cases hc : c.lease with
  | none =>
    simp only [bind_ok, uncurry_apply_pair]
    rw [key none hc.symm]
    rcases ht with rfl | rfl | rfl <;> rfl
  | some l =>
    simp only [bind_ok, uncurry_apply_pair]
    rw [key (some l) hc.symm]
    rcases ht with rfl | rfl | rfl <;> rfl

/-- `Client.fire_ordinary` answering true found output room. -/
theorem fire_ordinary_true (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (true, c₁)) :
    Client.output_room asRef cl inst c = ok true ∧
      (match t with
        | .Choose => ∃ row, Client.first_acceptable asRef cl inst c = ok row ∧
            ((row < OFFERS ∧ Client.choose asRef cl inst EInst c entropy row = ok c₁) ∨
              (¬ row < OFFERS ∧ c₁ = { c with choose_at := none }))
        | .Start => Client.start asRef cl inst EInst c entropy = ok c₁
        | .Retry => Client.retry asRef cl inst EInst c entropy = ok c₁
        | _ => Client.give_up asRef cl inst EInst c entropy = ok c₁) := by
  unfold Client.fire_ordinary at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
  cases b with
  | false => simp at h
  | true =>
    rw [ite_eq_left rfl] at h
    refine ⟨hb, ?_⟩
    cases t
    case Choose =>
      obtain ⟨row, hrow, h⟩ := bind_eq_ok _ _ _ h
      refine ⟨row, hrow, ?_⟩
      by_cases hr : row < OFFERS
      · rw [ite_eq_left hr] at h
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok _ _ _ h
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
        subst h
        exact Or.inl ⟨hr, hc2⟩
      · rw [ite_eq_right hr] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
        exact Or.inr ⟨hr, h.symm⟩
    all_goals
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok _ _ _ h
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact hc2

end Timer

end DhcpClientStart

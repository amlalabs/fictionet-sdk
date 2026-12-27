import DhcpEngine.Lemmas.Client.Settle.Parts

/-! # The DHCP client's pump ends within its three rounds

`Client.pump` (`crates/engines/dhcp/src/lib.rs`) fires due timers at most three
times. From any client whose process start is at or before its clock, and
whose clock is far below `2^64` (`Calm`), the timers settle within those
rounds (`settles3`): an expiry, a start, a choice, a retransmission or a
give-up leaves no timer due; T1 can leave T2 due, and a give-up that keeps a
remembered lease can leave T1 and then T2 due, after which nothing is due.
Each round keeps the clock and leaves the process start at or before it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpClientTimers

open DhcpClientView

section Settle

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The process start is at or before the clock, which is far below `2^64`. -/
def Calm (c : Client B M V D W S OFFERS OUT) : Prop :=
  c.started_at.val ≤ c.now.val ∧ c.now.val ≤ 2 ^ 62

theorem calm_start (c : Client B M V D W S OFFERS OUT) (h : Calm c) :
    c.started_at.val + 60000 < 2 ^ 64 := by
  unfold Calm at h; omega

@[simp] theorem rch_none (now : U64) : rch now none = false := rfl

/-- No timer is due: no expiry has come, T1 has not in BOUND nor T2 in
RENEWING, and with no lease under check neither the retransmission moment
nor, in SELECTING with offers, the end of the collection. -/
theorem timerOf_none (c : Client B M V D W S OFFERS OUT)
    (hl : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
      (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false))
    (hc : ∀ l, c.candidate = some l → rch c.now l.expires = false)
    (hn : c.candidate = none → rch c.now c.next_at = false)
    (hsel : c.candidate = none → c.phase = .Selecting →
      c.offer_count.val = 0 ∨ rch c.now c.choose_at = false) :
    timerOf c = none := by
  unfold timerOf candOf afterOf idleOf
  cases hlc : c.lease with
  | none =>
    cases hcc : c.candidate with
    | none =>
      have h1 := hn hcc
      have h2 := hsel hcc
      cases hp : c.phase <;> simp_all
      all_goals (rcases h2 with h2 | h2 <;> simp_all)
    | some l' =>
      have h1 := hc l' hcc
      cases hp : c.phase <;> simp_all
  | some l =>
    obtain ⟨e1, e2, e3⟩ := hl l hlc
    cases hcc : c.candidate with
    | none =>
      have h1 := hn hcc
      have h2 := hsel hcc
      cases hp : c.phase <;> simp_all
      all_goals (rcases h2 with h2 | h2 <;> simp_all)
    | some l' =>
      have h1 := hc l' hcc
      cases hp : c.phase <;> simp_all

/-- What a due timer says about the state it fires from. -/
theorem after_facts (c : Client B M V D W S OFFERS OUT) (cand t2 t1 : Bool) (t : Timer)
    (h : afterOf c cand t2 t1 = some t) :
    (t = .Renew ∧ c.phase = .Bound ∧ t1 = true) ∨ (t = .Rebind ∧ c.phase = .Renewing ∧ t2 = true) ∨
    (cand = false ∧ (c.phase = .Bound → t1 = false) ∧ (c.phase = .Renewing → t2 = false) ∧
      ((t = .Choose ∧ c.phase = .Selecting) ∨
        (retryOf c = some t ∧ (c.phase = .Selecting →
          c.offer_count.val = 0 ∨ rch c.now c.choose_at = false)))) := by
  unfold afterOf idleOf at h
  split at h <;> split_ifs at h <;> simp_all
  all_goals (rcases Nat.eq_zero_or_pos c.offer_count.val with hz | hz <;> simp_all)

theorem timer_facts (c : Client B M V D W S OFFERS OUT) (t : Timer) (h : timerOf c = some t) :
    (t ≠ .Expire → ∀ l, c.lease = some l → rch c.now l.expires = false) ∧
    (t ≠ .Expire → t ≠ .CandidateExpire → ∀ l, c.candidate = some l → rch c.now l.expires = false) ∧
    (t = .Expire ∨ t = .CandidateExpire ∨
      ∃ t2 t1, afterOf c c.candidate.isSome t2 t1 = some t ∧
        (∀ l, c.lease = some l → t2 = rch c.now l.t2 ∧ t1 = rch c.now l.t1) ∧
        (c.lease = none → t2 = false ∧ t1 = false)) := by
  unfold timerOf candOf at h
  cases hlc : c.lease with
  | none =>
    cases hcc : c.candidate with
    | none =>
      simp only [hlc, hcc] at h
      exact ⟨by simp, by simp, Or.inr (Or.inr ⟨false, false, by simpa using h, ⟨by simp, by simp⟩⟩)⟩
    | some l' =>
      simp only [hlc, hcc] at h
      split_ifs at h with hx
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨by simp, by simp, Or.inr (Or.inl rfl)⟩
      · refine ⟨by simp, ?_, Or.inr (Or.inr ⟨false, false, by simpa using h, ⟨by simp, by simp⟩⟩)⟩
        intro _ _ l2 hl2; cases hl2; simpa using hx
  | some l =>
    simp only [hlc] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨fun h => absurd rfl h, fun h => absurd rfl h, Or.inl rfl⟩
    · have hxl : ∀ l2, some l = some l2 → rch c.now l2.expires = false := by
        intro l2 hl2; cases hl2; simpa using hx
      cases hcc : c.candidate with
      | none =>
        simp only [hcc] at h
        exact ⟨fun _ => hxl, by simp,
          Or.inr (Or.inr ⟨_, _, by simpa using h, ⟨fun l2 hl2 => by cases hl2; exact ⟨rfl, rfl⟩, by simp⟩⟩)⟩
      | some l' =>
        simp only [hcc] at h
        split_ifs at h with hy
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨fun _ => hxl, fun _ h => absurd rfl h, Or.inr (Or.inl rfl)⟩
        · refine ⟨fun _ => hxl, ?_,
            Or.inr (Or.inr ⟨_, _, by simpa using h, ⟨fun l2 hl2 => by cases hl2; exact ⟨rfl, rfl⟩, by simp⟩⟩)⟩
          intro _ _ l2 hl2; cases hl2; simpa using hy

/-- `retryOf` names only the start, a retransmission or a give-up, and no
timer of BOUND. -/
theorem retryOf_kind (c : Client B M V D W S OFFERS OUT) (t : Timer) (h : retryOf c = some t) :
    (t = .Start ∨ t = .Retry ∨ t = .GiveUp) ∧ c.phase ≠ .Bound := by
  unfold retryOf at h
  cases hp : c.phase <;> simp only [hp] at h <;>
    first
    | (split_ifs at h <;> simp_all)
    | simp_all

theorem timer_of_timer (c : Client B M V D W S OFFERS OUT) (t : Timer) (hcalm : Calm c)
    (ht : Client.timer asRef cl inst c = ok (some t)) : timerOf c = some t := by
  rw [timer_eq asRef cl inst c (calm_start c hcalm)] at ht
  simpa using ht

theorem quiet_of_none (entropy : E) (c : Client B M V D W S OFFERS OUT) (hcalm : Calm c)
    (h : timerOf c = none) : Quiet asRef cl inst EInst entropy c :=
  fire_eq_none asRef cl inst EInst entropy c (calm_start c hcalm) h

theorem settles_of_quiet (entropy : E) (k : Nat) (c : Client B M V D W S OFFERS OUT)
    (h : Quiet asRef cl inst EInst entropy c) : Settles asRef cl inst EInst entropy k c := by
  cases k with
  | zero => exact h
  | succ k => exact Or.inl h

theorem settles_mono (entropy : E) :
    ∀ (k : Nat) (c : Client B M V D W S OFFERS OUT),
      Settles asRef cl inst EInst entropy k c → Settles asRef cl inst EInst entropy (k + 1) c
  | 0, c, h => Or.inl h
  | k + 1, c, h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun t c₁ ht hf => settles_mono entropy k c₁ (h t c₁ ht hf)

/-- After T2 in RENEWING nothing is due. -/
theorem rebind_quiet (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hcalm : Calm c) (hlc : c.lease = some l) (hx : rch c.now l.expires = false)
    (hc : ∀ l', c.candidate = some l' → rch c.now l'.expires = false)
    (h : Client.begin_renewal asRef cl inst EInst c entropy true = ok c₁) :
    Calm c₁ ∧ Quiet asRef cl inst EInst entropy c₁ := by
  have hp := begin_renewal_post asRef cl inst EInst c c₁ entropy true l hlc h
  have e1 := hp.phase
  simp only [↓reduceIte] at e1
  have hcalm₁ : Calm c₁ := by
    unfold Calm at hcalm ⊢; rw [hp.now]; rcases hp.started_at with e5 | e5 <;> rw [e5] <;> omega
  refine ⟨hcalm₁, quiet_of_none asRef cl inst EInst entropy c₁ hcalm₁ (timerOf_none c₁ ?_ ?_ ?_ ?_)⟩
  · intro l' hl'
    rw [hp.lease, hlc] at hl'; cases hl'
    rw [hp.now, e1]; exact ⟨hx, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  · intro l' hl'; rw [hp.candidate] at hl'; rw [hp.now]; exact hc l' hl'
  · intro _; rw [hp.now]; exact hp.next_at_unreached
  · intro _ hph; rw [e1] at hph; cases hph

/-- After T1 in BOUND, T2 may be due, and then nothing. -/
theorem renew_settles (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hcalm : Calm c) (hlc : c.lease = some l) (hx : rch c.now l.expires = false)
    (hc : ∀ l', c.candidate = some l' → rch c.now l'.expires = false)
    (h : Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁) :
    Calm c₁ ∧ Settles asRef cl inst EInst entropy 1 c₁ := by
  have hp := begin_renewal_post asRef cl inst EInst c c₁ entropy false l hlc h
  have e1 := hp.phase
  simp only [Bool.false_eq_true, ↓reduceIte] at e1
  have hcalm₁ : Calm c₁ := by
    unfold Calm at hcalm ⊢; rw [hp.now]; rcases hp.started_at with e5 | e5 <;> rw [e5] <;> omega
  have hl₁ : c₁.lease = some l := by rw [hp.lease, hlc]
  have hc₁ : ∀ l', c₁.candidate = some l' → rch c₁.now l'.expires = false := by
    intro l' hl'; rw [hp.candidate] at hl'; rw [hp.now]; exact hc l' hl'
  refine ⟨hcalm₁, ?_⟩
  cases ht2 : rch c₁.now l.t2 with
  | false =>
    refine Or.inl (quiet_of_none asRef cl inst EInst entropy c₁ hcalm₁ (timerOf_none c₁ ?_ hc₁ ?_ ?_))
    · intro l' hl'; rw [hl₁] at hl'; cases hl'
      have ht2' : rch c.now l.t2 = false := by rw [← hp.now]; exact ht2
      rw [hp.now, e1]; exact ⟨hx, ⟨fun h => (by cases h), fun _ => ht2'⟩⟩
    · intro _; rw [hp.now]; exact hp.next_at_unreached
    · intro _ hph; rw [e1] at hph; cases hph
  | true =>
    refine Or.inr fun t c₂ ht hf => ?_
    have htm := timer_of_timer asRef cl inst c₁ t hcalm₁ ht
    have hrb : t = .Rebind := by
      have hx₁ : rch c₁.now l.expires = false := by rw [hp.now]; exact hx
      unfold timerOf candOf at htm
      rw [hl₁] at htm
      simp only [hx₁, Bool.false_eq_true, ↓reduceIte, ht2] at htm
      cases hcc : c₁.candidate with
      | none =>
        simp only [hcc] at htm
        unfold afterOf at htm; rw [e1] at htm; simpa using htm.symm
      | some l' =>
        simp only [hcc, hc₁ l' hcc, Bool.false_eq_true, ↓reduceIte] at htm
        unfold afterOf at htm; rw [e1] at htm; simpa using htm.symm
    subst hrb
    rw [fire_eq_some asRef cl inst EInst entropy c₁ .Rebind (calm_start c₁ hcalm₁) htm] at hf
    unfold fireBody at hf
    obtain ⟨c₃, hc₃, hf⟩ := bind_ok_inv _ _ _ hf
    simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
    subst hf
    exact (rebind_quiet asRef cl inst EInst entropy c₁ c₃ l hcalm₁ hl₁ (by rw [hp.now]; exact hx)
      hc₁ hc₃).2

/-- BOUND with a lease not expired and nothing to retransmit settles within
two rounds: T1, then T2. -/
theorem bound_settles (entropy : E) (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hcalm : Calm c) (hp : c.phase = .Bound) (hlc : c.lease = some l)
    (hx : rch c.now l.expires = false) (hcc : c.candidate = none) (hn : c.next_at = none) :
    Settles asRef cl inst EInst entropy 2 c := by
  cases ht1 : rch c.now l.t1 with
  | false =>
    refine Or.inl (quiet_of_none asRef cl inst EInst entropy c hcalm (timerOf_none c ?_ ?_ ?_ ?_))
    · intro l' hl'; rw [hlc] at hl'; cases hl'
      exact ⟨hx, fun _ => ht1, fun h => by rw [hp] at h; cases h⟩
    · intro l' hl'; rw [hcc] at hl'; cases hl'
    · intro _; rw [hn]; rfl
    · intro _ h; rw [hp] at h; cases h
  | true =>
    refine Or.inr fun t c₁ ht hf => ?_
    have htm := timer_of_timer asRef cl inst c t hcalm ht
    have hrn : t = .Renew := by
      unfold timerOf candOf at htm
      rw [hlc] at htm
      simp only [hx, Bool.false_eq_true, ↓reduceIte, hcc] at htm
      unfold afterOf at htm; rw [hp] at htm; simpa [ht1] using htm.symm
    subst hrn
    rw [fire_eq_some asRef cl inst EInst entropy c .Renew (calm_start c hcalm) htm] at hf
    unfold fireBody at hf
    obtain ⟨c₂, hc₂, hf⟩ := bind_ok_inv _ _ _ hf
    simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
    subst hf
    exact (renew_settles asRef cl inst EInst entropy c c₂ l hcalm hlc hx
      (fun l' hl' => by rw [hcc] at hl'; cases hl') hc₂).2

/-- What a due timer that waits for room says about its state. -/
theorem ordinary_facts (c : Client B M V D W S OFFERS OUT) (t : Timer) (h : timerOf c = some t)
    (hk : t = .Choose ∨ t = .Start ∨ t = .Retry ∨ t = .GiveUp) :
    c.candidate = none ∧
    (∀ l, c.lease = some l → rch c.now l.expires = false ∧
      (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false)) ∧
    ((t = .Choose ∧ c.phase = .Selecting) ∨
      (retryOf c = some t ∧ (c.phase = .Selecting →
        c.offer_count.val = 0 ∨ rch c.now c.choose_at = false))) := by
  obtain ⟨fl, -, fk⟩ := timer_facts c t h
  have hne : t ≠ .Expire := by rcases hk with rfl | rfl | rfl | rfl <;> simp
  rcases fk with h1 | h1 | ⟨t2, t1, ha, ⟨hlt, -⟩⟩
  · exact absurd h1 hne
  · rcases hk with rfl | rfl | rfl | rfl <;> cases h1
  rcases after_facts c _ t2 t1 t ha with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨hcand, hb, hr, hrest⟩
  · rcases hk with rfl | rfl | rfl | rfl <;> cases h2
  · rcases hk with rfl | rfl | rfl | rfl <;> cases h2
  refine ⟨?_, ?_, hrest⟩
  · cases hcc : c.candidate with
    | none => rfl
    | some _ => simp [hcc] at hcand
  · intro l hl
    obtain ⟨e2, e1⟩ := hlt l hl
    exact ⟨fl hne l hl, fun hp => by rw [← e1]; exact hb hp, fun hp => by rw [← e2]; exact hr hp⟩

/-- A state after a stage with nothing due settles at once. -/
theorem post_quiet (entropy : E) (k : Nat) (c c₁ : Client B M V D W S OFFERS OUT) (hcalm : Calm c)
    (hnow : c₁.now = c.now) (hst : c₁.started_at = c.started_at ∨ c₁.started_at = c.now)
    (hl : ∀ l, c₁.lease = some l → rch c.now l.expires = false ∧
      (c₁.phase = .Bound → rch c.now l.t1 = false) ∧ (c₁.phase = .Renewing → rch c.now l.t2 = false))
    (hc : ∀ l, c₁.candidate = some l → rch c.now l.expires = false)
    (hn : rch c.now c₁.next_at = false)
    (hsel : c₁.phase = .Selecting → c₁.offer_count.val = 0 ∨ rch c.now c₁.choose_at = false) :
    Calm c₁ ∧ Settles asRef cl inst EInst entropy k c₁ := by
  have hcalm₁ : Calm c₁ := by
    unfold Calm at hcalm ⊢; rw [hnow]; rcases hst with e | e <;> rw [e] <;> omega
  refine ⟨hcalm₁, settles_of_quiet asRef cl inst EInst entropy k c₁
    (quiet_of_none asRef cl inst EInst entropy c₁ hcalm₁ (timerOf_none c₁ ?_ ?_ ?_ ?_))⟩
  · rw [hnow]; exact hl
  · rw [hnow]; exact hc
  · intro _; rw [hnow]; exact hn
  · intro _; rw [hnow]; exact hsel

/-- A retransmission leaves nothing due. -/
theorem retry_settles (entropy : E) (k : Nat) (c c₁ : Client B M V D W S OFFERS OUT)
    (hcalm : Calm c) (hcn : c.candidate = none)
    (hlf : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
      (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false))
    (hsel : c.phase = .Selecting → c.offer_count.val = 0 ∨ rch c.now c.choose_at = false)
    (h : Client.retry asRef cl inst EInst c entropy = ok c₁) :
    Calm c₁ ∧ Settles asRef cl inst EInst entropy k c₁ := by
  have hp := retry_post asRef cl inst EInst c c₁ entropy h
  refine post_quiet asRef cl inst EInst entropy k c c₁ hcalm hp.now (Or.inl hp.started_at)
    ?_ ?_ hp.next_at_unreached ?_
  · intro l hl; rw [hp.lease] at hl; rw [hp.phase]; exact hlf l hl
  · intro l hl; rw [hp.candidate, hcn] at hl; cases hl
  · intro hph
    rw [hp.phase] at hph
    rcases hp.offers_kept with ⟨ec, eh⟩ | ez
    · rw [ec, eh]; exact hsel hph
    · left; rw [ez]; rfl

/-- The end of the collection with no acceptable offer: at most a
retransmission is then due. -/
theorem choose_none_settles (entropy : E) (c : Client B M V D W S OFFERS OUT)
    (hcalm : Calm c) (hp : c.phase = .Selecting) (hcn : c.candidate = none)
    (hlf : ∀ l, c.lease = some l → rch c.now l.expires = false) :
    Settles asRef cl inst EInst entropy 1 { c with choose_at := none } := by
  have hcalm₁ : Calm { c with choose_at := none } := hcalm
  cases hr : rch c.now c.next_at with
  | false =>
    refine Or.inl (quiet_of_none asRef cl inst EInst entropy _ hcalm₁ (timerOf_none _ ?_ ?_ ?_ ?_))
    · intro l hl
      exact ⟨hlf l hl, fun h => (by simp [hp] at h), fun h => (by simp [hp] at h)⟩
    · intro l hl; simp [hcn] at hl
    · intro _; exact hr
    · intro _ _; right; rfl
  | true =>
    refine Or.inr fun t c₂ ht hf => ?_
    have htm := timer_of_timer asRef cl inst _ t hcalm₁ ht
    have htr : t = .Retry := by
      have hx : timerOf { c with choose_at := none } = some .Retry := by
        unfold timerOf candOf afterOf retryOf
        cases hlc : c.lease with
        | none => simp [hcn, hp, hr, rch_none]
        | some l => simp [hcn, hp, hr, rch_none, hlf l hlc]
      rw [hx] at htm; simpa using htm.symm
    subst htr
    rw [fire_eq_some asRef cl inst EInst entropy _ .Retry (calm_start _ hcalm₁) htm] at hf
    have hf' : Client.fire_ordinary asRef cl inst EInst { c with choose_at := none } entropy .Retry =
        ok (true, c₂) := hf
    rcases fire_ordinary_post asRef cl inst EInst _ c₂ entropy .Retry hf' with
      ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, hrt⟩ | ⟨⟨-, -, h1⟩, -⟩
    · cases h1
    · cases h1
    · exact (retry_settles asRef cl inst EInst entropy 0 _ c₂ hcalm₁ hcn
        (fun l hl => ⟨hlf l hl, fun h => (by simp [hp] at h), fun h => (by simp [hp] at h)⟩)
        (fun _ => Or.inr rfl) hrt).2
    · exact absurd rfl h1

/-- From any calm client the pump settles within its three rounds. -/
theorem settles3 (entropy : E) (c : Client B M V D W S OFFERS OUT) (hcalm : Calm c) :
    Settles asRef cl inst EInst entropy 3 c := by
  cases h0 : timerOf c with
  | none => exact Or.inl (quiet_of_none asRef cl inst EInst entropy c hcalm h0)
  | some t0 =>
  refine Or.inr fun t c₁ ht hf => ?_
  have htm := timer_of_timer asRef cl inst c t hcalm ht
  obtain ⟨fl, fc, fk⟩ := timer_facts c t htm
  rw [fire_eq_some asRef cl inst EInst entropy c t (calm_start c hcalm) htm] at hf
  by_cases hk : leaseKind t = true
  · cases t <;> simp only [leaseKind, Bool.false_eq_true] at hk
    · -- the lease expires
      unfold fireBody at hf
      obtain ⟨c₂, hc₂, hf⟩ := bind_ok_inv _ _ _ hf
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
      subst hf
      have hp := expire_post asRef cl inst EInst c c₂ entropy _ hc₂
      exact (post_quiet asRef cl inst EInst entropy 2 c c₂ hcalm hp.now (Or.inl hp.started_at)
        (fun l hl => by rw [hp.lease] at hl; cases hl)
        (fun l hl => by rw [hp.candidate] at hl; cases hl) hp.next_at_unreached
        (fun hph => by rw [hp.phase] at hph; cases hph)).2
    · -- the lease under check expires
      unfold fireBody at hf
      obtain ⟨c₂, hc₂, hf⟩ := bind_ok_inv _ _ _ hf
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
      subst hf
      have hp := restart_post asRef cl inst EInst c c₂ entropy _ hc₂
      exact (post_quiet asRef cl inst EInst entropy 2 c c₂ hcalm hp.now (Or.inl hp.started_at)
        (fun l hl => by rw [hp.lease] at hl; cases hl)
        (fun l hl => by rw [hp.candidate] at hl; cases hl) hp.next_at_unreached
        (fun hph => by rw [hp.phase] at hph; cases hph)).2
    · -- T2
      rcases fk with h1 | h1 | ⟨t2, t1, ha, ⟨hlt, hnone⟩⟩
      · cases h1
      · cases h1
      have ht2 : t2 = true := by
        rcases after_facts c _ t2 t1 .Rebind ha with ⟨h2, -⟩ | ⟨-, -, h2⟩ | ⟨-, -, -, h2⟩
        · cases h2
        · exact h2
        · rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
          · cases h2
          · rcases (retryOf_kind c _ h2).1 with h3 | h3 | h3 <;> cases h3
      cases hlc : c.lease with
      | none => rw [(hnone hlc).1] at ht2; cases ht2
      | some l =>
        unfold fireBody at hf
        obtain ⟨c₂, hc₂, hf⟩ := bind_ok_inv _ _ _ hf
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
        subst hf
        exact settles_of_quiet asRef cl inst EInst entropy 2 c₂
          (rebind_quiet asRef cl inst EInst entropy c c₂ l hcalm hlc (fl (by simp) l hlc)
            (fc (by simp) (by simp)) hc₂).2
    · -- T1
      rcases fk with h1 | h1 | ⟨t2, t1, ha, ⟨hlt, hnone⟩⟩
      · cases h1
      · cases h1
      have ht1 : t1 = true := by
        rcases after_facts c _ t2 t1 .Renew ha with ⟨-, -, h2⟩ | ⟨h2, -⟩ | ⟨-, -, -, h2⟩
        · exact h2
        · cases h2
        · rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
          · cases h2
          · rcases (retryOf_kind c _ h2).1 with h3 | h3 | h3 <;> cases h3
      cases hlc : c.lease with
      | none => rw [(hnone hlc).2] at ht1; cases ht1
      | some l =>
        unfold fireBody at hf
        obtain ⟨c₂, hc₂, hf⟩ := bind_ok_inv _ _ _ hf
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
        subst hf
        exact settles_mono asRef cl inst EInst entropy 1 c₂
          (renew_settles asRef cl inst EInst entropy c c₂ l hcalm hlc (fl (by simp) l hlc)
            (fc (by simp) (by simp)) hc₂).2
  · have hk' : t = .Choose ∨ t = .Start ∨ t = .Retry ∨ t = .GiveUp := by
      cases t <;> simp_all [leaseKind]
    obtain ⟨hcn, hlf, hkind⟩ := ordinary_facts c t htm hk'
    have hf' : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (true, c₁) := by
      rcases hk' with rfl | rfl | rfl | rfl <;> exact hf
    rcases fire_ordinary_post asRef cl inst EInst c c₁ entropy t hf' with
      ⟨rfl, ⟨row, hch⟩ | rfl⟩ | ⟨rfl, hs⟩ | ⟨rfl, hrt⟩ | ⟨⟨hn1, hn2, hn3⟩, hg⟩
    · have hp := choose_post asRef cl inst EInst c c₁ entropy row hch
      exact (post_quiet asRef cl inst EInst entropy 2 c c₁ hcalm hp.now (Or.inl hp.started_at)
        (fun l hl => by
          rw [hp.lease] at hl
          exact ⟨(hlf l hl).1, fun hph => (by rw [hp.phase] at hph; cases hph),
            fun hph => (by rw [hp.phase] at hph; cases hph)⟩)
        (fun l hl => by rw [hp.candidate, hcn] at hl; cases hl) hp.next_at_unreached
        (fun hph => by rw [hp.phase] at hph; cases hph)).2
    · have hp : c.phase = .Selecting := by
        rcases hkind with ⟨-, hp⟩ | ⟨h2, -⟩
        · exact hp
        · rcases (retryOf_kind c _ h2).1 with h3 | h3 | h3 <;> cases h3
      exact settles_mono asRef cl inst EInst entropy 1 _
        (choose_none_settles asRef cl inst EInst entropy c hcalm hp hcn (fun l hl => (hlf l hl).1))
    · have hp := start_post asRef cl inst EInst c c₁ entropy hs
      exact (post_quiet asRef cl inst EInst entropy 2 c c₁ hcalm hp.now (Or.inr hp.started_at)
        (fun l hl => by
          rw [hp.lease] at hl
          exact ⟨(hlf l hl).1,
            fun hph => (by rcases hp.phase with e1 | e1 <;> rw [e1] at hph <;> cases hph),
            fun hph => (by rcases hp.phase with e1 | e1 <;> rw [e1] at hph <;> cases hph)⟩)
        (fun l hl => by rw [hp.candidate, hcn] at hl; cases hl) hp.next_at_unreached
        (fun _ => Or.inl (by rw [hp.offer_count]; rfl))).2
    · have hsel : c.phase = .Selecting → c.offer_count.val = 0 ∨ rch c.now c.choose_at = false := by
        rcases hkind with ⟨h2, -⟩ | ⟨-, h2⟩
        · cases h2
        · exact h2
      exact (retry_settles asRef cl inst EInst entropy 2 c c₁ hcalm hcn hlf hsel hrt).2
    · have htg : t = .GiveUp := by
        rcases hk' with h2 | h2 | h2 | h2
        · exact absurd h2 hn1
        · exact absurd h2 hn2
        · exact absurd h2 hn3
        · exact h2
      subst htg
      rcases give_up_post asRef cl inst EInst c c₁ entropy hg with hp | hp | hp
      · exact (post_quiet asRef cl inst EInst entropy 2 c c₁ hcalm hp.now (Or.inl hp.started_at)
          (fun l hl => by
            rw [hp.lease] at hl
            exact ⟨(hlf l hl).1, fun hph => (by rw [hp.phase] at hph; cases hph),
              fun hph => (by rw [hp.phase] at hph; cases hph)⟩)
          (fun l hl => by rw [hp.candidate, hcn] at hl; cases hl) (by rw [hp.next_at]; rfl)
          (fun hph => by rw [hp.phase] at hph; cases hph)).2
      · obtain ⟨l, -, hx, hfb⟩ := hp.lease_saved
        obtain ⟨l', e2, ex, ⟨-, -⟩⟩ := hfb.lease_copy
        have hcalm₁ : Calm c₁ := by
          unfold Calm at hcalm ⊢; rw [hfb.now, hfb.started_at]; exact hcalm
        exact bound_settles asRef cl inst EInst entropy c₁ l' hcalm₁ hfb.phase e2
          (by rw [hfb.now, ex]; exact hx) (by rw [hfb.candidate, hcn]) hfb.next_at
      · exact (post_quiet asRef cl inst EInst entropy 2 c c₁ hcalm hp.now (Or.inl hp.started_at)
          (fun l hl => by rw [hp.lease] at hl; cases hl)
          (fun l hl => by rw [hp.candidate] at hl; cases hl) hp.next_at_unreached
          (fun hph => by rw [hp.phase] at hph; cases hph)).2

end Settle

end DhcpClientTimers

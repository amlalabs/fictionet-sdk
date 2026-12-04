import DhcpEngine.Lemmas.Client.Stage.Renew.Trace

/-! # What a due T1, T2 or retransmission timer says about the client

`Client.timer` answers `Renew` only in BOUND at T1 before the expiry,
`Rebind` only in RENEWING at T2 before the expiry, and `Retry` only with no
lease under check, at the retransmission moment, before the expiry and (in
RENEWING) before T2, in a phase that retransmits. `Client.fire` then runs
`Client.begin_renewal` or, with output room, `Client.retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes reached_spec)

namespace DhcpClientStageRenew

open DhcpClientView

section Timer

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `reached` as a Boolean. -/
def reachedB (now : U64) (target : Option U64) : Bool :=
  match target with
  | none => false
  | some t => decide (t ≤ now)

theorem reached_eq (now : U64) (target : Option U64) :
    reached now target = ok (reachedB now target) := reached_spec now target

theorem reachedB_true (now : U64) (target : Option U64) (h : reachedB now target = true) :
    ∃ t, target = some t ∧ t.val ≤ now.val := by
  cases target with
  | none => cases h
  | some t =>
    refine ⟨t, rfl, ?_⟩
    have : t ≤ now := of_decide_eq_true h
    exact (UScalar.le_equiv _ _).1 this

theorem reachedB_false (now : U64) (t : U64) (h : reachedB now (some t) = false) :
    now.val < t.val := by
  have : ¬ t ≤ now := of_decide_eq_false h
  have h' : ¬ t.val ≤ now.val := fun h'' => this ((UScalar.le_equiv _ _).2 h'')
  omega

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
  obtain ⟨⟨expired, t2, t1⟩, hlt, h⟩ := bind_eq_ok _ _ _ h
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
    obtain ⟨⟨o, cand, cexp⟩, hct, h⟩ := bind_eq_ok _ _ _ h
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

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

/-- `Client.retry_or_give_up` answers a retransmission or a give-up. -/
theorem retry_or_give_up_cases (c : Client B M V D W S OFFERS OUT) (o : Option Timer)
    (h : Client.retry_or_give_up asRef cl inst c = ok o) :
    o = some .GiveUp ∨ o = some .Retry := by
  unfold Client.retry_or_give_up at h
  obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
  split at h
  · exact Or.inl (ok_inj h).symm
  · exact Or.inr (ok_inj h).symm

/-- `Client.retry_timer` answers no timer, a start, a retransmission or a
give-up; a retransmission only in a phase with an exchange. -/
theorem retry_timer_cases (c : Client B M V D W S OFFERS OUT) (o : Option Timer)
    (h : Client.retry_timer asRef cl inst c = ok o) :
    (o = none ∨ o = some .Start ∨ o = some .Retry ∨ o = some .GiveUp) ∧
    (o = some .Retry → c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
      c.phase = .Renewing ∨ c.phase = .Rebinding ∨ c.phase = .Informing) := by
  unfold Client.retry_timer at h
  cases hp : c.phase <;> simp only [hp] at h
  case Init | InitReboot =>
    rw [← ok_inj h]
    exact ⟨Or.inr (Or.inl rfl), fun h' => by cases h'⟩
  case Bound | Informed | Stopped =>
    rw [← ok_inj h]
    exact ⟨Or.inl rfl, fun h' => by cases h'⟩
  case Selecting | Renewing | Rebinding =>
    rw [← ok_inj h]
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun _ => by simp⟩
  case Requesting | Rebooting =>
    rcases retry_or_give_up_cases asRef cl inst c o h with rfl | rfl
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h' => by cases h'⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun _ => by simp⟩
  case Informing =>
    obtain ⟨i, -, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
    split at h
    · rw [← ok_inj h]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h' => by cases h'⟩
    · rw [← ok_inj h]
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun _ => by simp⟩

/-- A phase whose timer is only the retransmission moment, once no lease is
under check and the moment has come, answers `Client.retry_timer`. -/
theorem plain_branch (c : Client B M V D W S OFFERS OUT) (cand : Bool) (o : Option Timer)
    (ho : o ≠ none)
    (h : (if cand = true then ok none else do
          let b ← reached c.now c.next_at
          if b = true then Client.retry_timer asRef cl inst c else ok none) = ok o) :
    cand = false ∧ reachedB c.now c.next_at = true ∧ Client.retry_timer asRef cl inst c = ok o := by
  split at h
  · exact absurd (ok_inj h).symm ho
  · rename_i hc
    obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
    rw [reached_eq, Result.ok.injEq] at hb
    subst hb
    split at h
    · rename_i hb
      exact ⟨by simpa using hc, hb, h⟩
    · exact absurd (ok_inj h).symm ho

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
  · exact absurd (ok_inj h).symm ho
  · rename_i hc
    obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
    split at h
    · exact absurd (ok_inj h).symm hch
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok _ _ _ h
      rw [reached_eq, Result.ok.injEq] at hb1
      subst hb1
      split at h
      · rename_i hb
        exact ⟨by simpa using hc, hb, h⟩
      · exact absurd (ok_inj h).symm ho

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
      exact Or.inl ⟨rfl, h1, (Option.some.inj (ok_inj h)).symm⟩
    · rename_i h1
      obtain ⟨h2, h3, h4⟩ := plain_branch asRef cl inst c cand _ hne h
      exact Or.inr (Or.inr ⟨(fun _ => by simpa using h1), nofun, h2, ⟨h3, h4⟩⟩)
  case Renewing =>
    split at h
    · rename_i h1
      exact Or.inr (Or.inl ⟨rfl, h1, (Option.some.inj (ok_inj h)).symm⟩)
    · rename_i h1
      obtain ⟨h2, h3, h4⟩ := plain_branch asRef cl inst c cand _ hne h
      exact Or.inr (Or.inr ⟨nofun, (fun _ => by simpa using h1), h2, ⟨h3, h4⟩⟩)
  case Selecting =>
    obtain ⟨h2, h3, h4⟩ := selecting_branch asRef cl inst c cand _ hne hch' h
    exact Or.inr (Or.inr ⟨nofun, nofun, h2, ⟨h3, h4⟩⟩)
  all_goals
    obtain ⟨h2, h3, h4⟩ := plain_branch asRef cl inst c cand _ hne h
    exact Or.inr (Or.inr ⟨nofun, nofun, h2, ⟨h3, h4⟩⟩)

/-- `Client.timer` answering `t` (not an expiry or a choice): no lease or
an unexpired one, no lease under check (a lease under check answers no
timer but its expiry, T1 and T2), and `Client.timer_after_expiry`'s answer. -/
theorem timer_after_cases (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (hx : t ≠ .Expire) (hcx : t ≠ .CandidateExpire)
    (h : Client.timer asRef cl inst c = ok (some t)) :
    (∀ l, c.lease = some l → reachedB c.now l.expires = false) ∧
    ∃ cand t2 t1,
      (c.lease = none → t2 = false ∧ t1 = false) ∧
      (∀ l, c.lease = some l → t2 = reachedB c.now l.t2 ∧ t1 = reachedB c.now l.t1) ∧
      (cand = false → c.candidate = none) ∧
      Client.timer_after_expiry asRef cl inst c cand t2 t1 = ok (some t) := by
  obtain ⟨expired, t2, t1, ⟨hread, hexp, hrest⟩⟩ := timer_split asRef cl inst c _ h
  cases expired with
  | true => exact absurd (Option.some.inj (hexp rfl)) hx
  | false =>
    obtain ⟨hce, hcs, hcn⟩ := hrest rfl
    refine ⟨fun l hl => (hread.some_case l hl).1.symm, ?_⟩
    cases hc : c.candidate with
    | none =>
      exact ⟨false, t2, t1, ⟨fun hl => ⟨(hread.none_case hl).2.1, (hread.none_case hl).2.2⟩,
        fun l hl => ⟨(hread.some_case l hl).2.1, (hread.some_case l hl).2.2⟩,
        fun _ => rfl, hcn hc⟩⟩
    | some l =>
      cases hr : reachedB c.now l.expires with
      | true => exact absurd (Option.some.inj (hce l hc hr)) hcx
      | false =>
        exact ⟨true, t2, t1, ⟨fun hl => ⟨(hread.none_case hl).2.1, (hread.none_case hl).2.2⟩,
          fun l hl => ⟨(hread.some_case l hl).2.1, (hread.some_case l hl).2.2⟩,
          nofun, hcs l hc hr⟩⟩

/-- A due T1: BOUND, a lease at T1, unexpired. -/
theorem timer_renew_inv (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Renew)) :
    c.phase = .Bound ∧ ∃ l, c.lease = some l ∧ reachedB c.now l.expires = false ∧
      reachedB c.now l.t1 = true := by
  obtain ⟨hexp, cand, t2, ⟨t1, hnone, hsome, ⟨-, htae⟩⟩⟩ :=
    timer_after_cases asRef cl inst c .Renew nofun nofun h
  rcases tae_cases asRef cl inst c cand t2 t1 .Renew nofun htae with
    ⟨hp, ht1, -⟩ | ⟨-, -, hr⟩ | ⟨-, -, -, ⟨-, hr⟩⟩
  · refine ⟨hp, ?_⟩
    cases hl : c.lease with
    | none => rw [(hnone hl).2] at ht1; cases ht1
    | some l => exact ⟨l, rfl, hexp l hl, (hsome l hl).2 ▸ ht1⟩
  · cases hr
  · rcases (retry_timer_cases asRef cl inst c _ hr).1 with h' | h' | h' | h' <;> cases h'

/-- A due T2: RENEWING, a lease at T2, unexpired. -/
theorem timer_rebind_inv (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Rebind)) :
    c.phase = .Renewing ∧ ∃ l, c.lease = some l ∧ reachedB c.now l.expires = false ∧
      reachedB c.now l.t2 = true := by
  obtain ⟨hexp, cand, t2, ⟨t1, hnone, hsome, ⟨-, htae⟩⟩⟩ :=
    timer_after_cases asRef cl inst c .Rebind nofun nofun h
  rcases tae_cases asRef cl inst c cand t2 t1 .Rebind nofun htae with
    ⟨-, -, hr⟩ | ⟨hp, ht2, -⟩ | ⟨-, -, -, ⟨-, hr⟩⟩
  · cases hr
  · refine ⟨hp, ?_⟩
    cases hl : c.lease with
    | none => rw [(hnone hl).1] at ht2; cases ht2
    | some l => exact ⟨l, rfl, hexp l hl, (hsome l hl).1 ▸ ht2⟩
  · rcases (retry_timer_cases asRef cl inst c _ hr).1 with h' | h' | h' | h' <;> cases h'

/-- A due retransmission: no lease under check, the moment come, no lease
or an unexpired one (in BOUND not at T1, in RENEWING not at T2), in a phase
with an exchange. -/
theorem timer_retry_inv (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Retry)) :
    c.candidate = none ∧ reachedB c.now c.next_at = true ∧
    (∀ l, c.lease = some l → reachedB c.now l.expires = false ∧
      (c.phase = .Renewing → reachedB c.now l.t2 = false)) ∧
    (c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
      c.phase = .Renewing ∨ c.phase = .Rebinding ∨ c.phase = .Informing) := by
  obtain ⟨hexp, cand, t2, ⟨t1, -, hsome, ⟨hcand, htae⟩⟩⟩ :=
    timer_after_cases asRef cl inst c .Retry nofun nofun h
  rcases tae_cases asRef cl inst c cand t2 t1 .Retry nofun htae with
    ⟨-, -, hr⟩ | ⟨-, -, hr⟩ | ⟨-, hrn, hc, ⟨hnext, hr⟩⟩
  · cases hr
  · cases hr
  · refine ⟨hcand hc, hnext, fun l hl => ⟨hexp l hl, fun hp => (hsome l hl).1 ▸ hrn hp⟩,
      (retry_timer_cases asRef cl inst c _ hr).2 rfl⟩

end Timer

end DhcpClientStageRenew

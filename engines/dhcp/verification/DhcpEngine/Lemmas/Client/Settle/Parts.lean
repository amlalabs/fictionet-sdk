import DhcpEngine.Lemmas.Client.TimerOf

/-! # What each timer's code leaves, read forward

For each function a due timer runs (`Client.fire`), what the client looks
like after it, given only that the call answered `ok`: the fields the timers
read (`timerOf`). These `*_post` lemmas read the translated code of
`engines/dhcp/src/lib.rs` forward, so they need no hypothesis that a draw
or an addition succeeds. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpClientTimers

open DhcpClientView

section Parts

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

theorem add_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem sub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem rch_some_false (now t : U64) (h : now.val < t.val) : rch now (some t) = false := by
  simp only [rch, decide_eq_false_iff_not]
  intro hle
  have := (UScalar.le_equiv t now).1 hle
  omega

theorem retry_center_ge (a i : U64) (h : retry_center a = ok i) : 4000 ≤ i.val := by
  unfold retry_center at h
  split at h <;> simp only [Result.ok.injEq] at h <;> subst h <;> scalar_tac

theorem push_post (c c₁ : Client B M V D W S OFFERS OUT) (item : Output B)
    (h : Client.push asRef cl inst c item = ok c₁) : ∃ q, c₁ = { c with outputs := q } := by
  unfold Client.push at h
  obtain ⟨⟨r, q⟩, -, h⟩ := bind_ok_inv _ _ _ h
  rw [uncurry_apply_pair] at h
  simp only [Result.ok.injEq] at h
  exact ⟨q, h.symm⟩

theorem notice_post (c c₁ : Client B M V D W S OFFERS OUT) (n : Notice B)
    (h : Client.notice asRef cl inst c n = ok c₁) : ∃ q, c₁ = { c with outputs := q } := by
  unfold Client.notice at h
  exact push_post asRef cl inst c c₁ _ h

theorem emit_post (c c₁ : Client B M V D W S OFFERS OUT) (k : Kind)
    (h : Client.emit asRef cl inst c k = ok c₁) :
    ∃ ds q, c₁ = { c with discover_sent := ds, outputs := q } := by
  unfold Client.emit at h
  obtain ⟨send, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨q, rfl⟩ := push_post asRef cl inst c₂ c₁ _ h
  cases k <;> simp only [Result.ok.injEq] at hc₂ <;> subst hc₂
  · exact ⟨true, q, rfl⟩
  all_goals exact ⟨c.discover_sent, q, rfl⟩

theorem clear_offers_post (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.clear_offers asRef cl inst c = ok c₁) :
    ∃ a, c₁ = { c with offer_count := 0#usize, offers := a } := by
  obtain ⟨a, ha⟩ := DhcpEngineClient.clear_offers_spec asRef cl inst c
  rw [ha] at h
  simp only [Result.ok.injEq] at h
  exact ⟨a, h.symm⟩

/-- Timer-relevant fields after a restart, expiry, or failure. -/
structure RestartPost (c c₁ : Client B M V D W S OFFERS OUT) : Prop where
  phase : c₁.phase = .Init
  lease : c₁.lease = none
  candidate : c₁.candidate = none
  now : c₁.now = c.now
  started_at : c₁.started_at = c.started_at
  next_at_unreached : rch c.now c₁.next_at = false

/-- The fields the timers read after a restart. -/
theorem restart_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (d : U64)
    (h : Client.restart asRef cl inst EInst c entropy d = ok c₁) :
    RestartPost c c₁ := by
  unfold Client.restart at h
  obtain ⟨j, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i, hi, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i3, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a, rfl⟩ := clear_offers_post asRef cl inst _ c₂ hc₂
  simp only [Result.ok.injEq] at h
  subst h
  have h1 := add_ok hi
  have h2 := add_ok hi1
  have h3 := add_ok hi2
  have h1000 : (1000#u64).val = 1000 := rfl
  exact {
    phase := rfl
    lease := rfl
    candidate := rfl
    now := rfl
    started_at := rfl
    next_at_unreached := rch_some_false _ _ (by omega)
  }

theorem expire_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (a : U32)
    (h : Client.expire asRef cl inst EInst c entropy a = ok c₁) :
    RestartPost c c₁ := by
  unfold Client.expire at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₂ _ hc₂
  have hr := restart_post asRef cl inst EInst _ c₁ entropy _ h
  exact {
    phase := hr.phase, lease := hr.lease, candidate := hr.candidate, now := hr.now,
    started_at := hr.started_at, next_at_unreached := hr.next_at_unreached
  }

theorem fail_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.fail asRef cl inst EInst c entropy = ok c₁) :
    RestartPost c c₁ := by
  unfold Client.fail at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₂ _ hc₂
  have hr := restart_post asRef cl inst EInst _ c₁ entropy _ h
  exact {
    phase := hr.phase, lease := hr.lease, candidate := hr.candidate, now := hr.now,
    started_at := hr.started_at, next_at_unreached := hr.next_at_unreached
  }

theorem schedule_retry_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.schedule_retry asRef cl inst EInst c entropy = ok c₁) :
    ∃ t ei, c₁ = { c with next_at := some t, entropy_index := ei } ∧ c.now.val < t.val := by
  unfold Client.schedule_retry at h
  obtain ⟨att, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨j, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i, hi, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i4, -, h⟩ := bind_ok_inv _ _ _ h
  simp only [Result.ok.injEq] at h
  refine ⟨i3, i4, h.symm, ?_⟩
  have h1 := retry_center_ge _ _ hi
  have h2 := add_ok hi1
  have h3 := sub_ok hi2
  have h4 := add_ok hi3
  have h1000 : (1000#u64).val = 1000 := rfl
  omega

theorem schedule_renewal_post (c c₁ : Client B M V D W S OFFERS OUT) (tg : Option U64)
    (h : Client.schedule_renewal asRef cl inst c tg = ok c₁) :
    ∃ na, c₁ = { c with next_at := na } ∧ rch c.now na = false := by
  unfold Client.schedule_renewal at h
  cases tg with
  | none =>
    simp only [Result.ok.injEq] at h
    exact ⟨none, h.symm, rfl⟩
  | some t =>
    obtain ⟨half, -, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨w, hw, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i, hi, h⟩ := bind_ok_inv _ _ _ h
    simp only [Result.ok.injEq] at h
    refine ⟨some i, h.symm, rch_some_false _ _ ?_⟩
    have h1 := add_ok hi
    have h6 : (60000#u64).val = 60000 := rfl
    have hw' : 60000 ≤ w.val := by
      split at hw
      · rename_i hge
        simp only [Result.ok.injEq] at hw
        subst hw
        have := (UScalar.le_equiv _ _).1 hge
        omega
      · simp only [Result.ok.injEq] at hw
        subst hw
        omega
    omega

theorem select_xid_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (x : U32)
    (h : Client.select_xid asRef cl inst EInst c entropy = ok (x, c₁)) :
    ∃ ei, c₁ = { c with last_xid := some x, entropy_index := ei } := by
  unfold Client.select_xid at h
  obtain ⟨o, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨s1, xid⟩, hs1, h⟩ := bind_ok_inv _ _ _ h
  rw [uncurry_apply_pair] at h
  obtain ⟨i, -, h⟩ := bind_ok_inv _ _ _ h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hs : s1 = c := by
    cases o with
    | none =>
      obtain ⟨w, -, hw⟩ := bind_ok_inv _ _ _ hs1
      simp only [Result.ok.injEq, Prod.mk.injEq] at hw
      exact hw.1.symm
    | some p =>
      obtain ⟨w, -, hw⟩ := bind_ok_inv _ _ _ hs1
      simp only [Result.ok.injEq, Prod.mk.injEq] at hw
      exact hw.1.symm
  subst hs
  exact ⟨i, rfl⟩

theorem new_transaction_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.new_transaction asRef cl inst EInst c entropy = ok c₁) :
    ∃ x ei, c₁ = { c with
      xid := x, last_xid := some x, entropy_index := ei, tries := 1#u64, request_at := c.now } := by
  unfold Client.new_transaction at h
  obtain ⟨⟨x, c₂⟩, hx, h⟩ := bind_ok_inv _ _ _ h
  rw [uncurry_apply_pair] at h
  simp only [Result.ok.injEq] at h
  obtain ⟨ei, rfl⟩ := select_xid_post asRef cl inst EInst c c₂ entropy x hx
  exact ⟨x, ei, h.symm⟩

/-- Timer-relevant fields after `Client.begin_renewal`. -/
structure BeginRenewalPost (c c₁ : Client B M V D W S OFFERS OUT) (rb : Bool) : Prop where
  phase : c₁.phase = (if rb then Phase.Rebinding else Phase.Renewing)
  lease : c₁.lease = c.lease
  candidate : c₁.candidate = c.candidate
  now : c₁.now = c.now
  started_at : c₁.started_at = c.started_at ∨ c₁.started_at = c.now
  next_at_unreached : rch c.now c₁.next_at = false

/-- The fields the timers read after `Client.begin_renewal`. -/
theorem begin_renewal_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (rb : Bool)
    (l : Lease B) (hl : c.lease = some l)
    (h : Client.begin_renewal asRef cl inst EInst c entropy rb = ok c₁) :
    BeginRenewalPost c c₁ rb := by
  unfold Client.begin_renewal at h
  simp only [hl, bind_ok, uncurry] at h
  obtain ⟨ks, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨st, hst, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨p, hp, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨x, ei, rfl⟩ := new_transaction_post asRef cl inst EInst _ c₂ entropy hc₂
  have hst' : st = c.started_at ∨ st = c.now := by
    split at hst <;> simp only [Result.ok.injEq] at hst <;> simp [← hst]
  have hp' : p = (if rb then Phase.Rebinding else Phase.Renewing) := by
    split at hp <;> simp only [Result.ok.injEq] at hp <;> simp_all
  split at h <;>
    (obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
     obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ c₃ _ hc₃
     obtain ⟨na, rfl, hna⟩ := schedule_renewal_post asRef cl inst _ c₁ _ h
     exact {
       phase := hp'
       lease := hl.symm
       candidate := rfl
       now := rfl
       started_at := hst'
       next_at_unreached := hna
     })

/-- Timer-relevant fields after `Client.choose`. -/
structure ChoosePost (c c₁ : Client B M V D W S OFFERS OUT) : Prop where
  phase : c₁.phase = .Requesting
  lease : c₁.lease = c.lease
  candidate : c₁.candidate = c.candidate
  now : c₁.now = c.now
  started_at : c₁.started_at = c.started_at
  next_at_unreached : rch c.now c₁.next_at = false

/-- The fields the timers read after `Client.choose`. -/
theorem choose_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (row : Usize)
    (h : Client.choose asRef cl inst EInst c entropy row = ok c₁) :
    ChoosePost c c₁ := by
  unfold Client.choose at h
  obtain ⟨o, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨off, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨off1, xid, srv, addr⟩, -, h⟩ := bind_ok_inv _ _ _ h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ c₂ _ hc₂
  obtain ⟨t, ei, rfl, ht⟩ := schedule_retry_post asRef cl inst EInst _ c₁ entropy h
  exact {
    phase := rfl
    lease := rfl
    candidate := rfl
    now := rfl
    started_at := rfl
    next_at_unreached := rch_some_false _ _ ht
  }

/-- Timer-relevant fields after `Client.start`. -/
structure StartPost (c c₁ : Client B M V D W S OFFERS OUT) : Prop where
  phase : c₁.phase = .Selecting ∨ c₁.phase = .Rebooting
  offer_count : c₁.offer_count = 0#usize
  lease : c₁.lease = c.lease
  candidate : c₁.candidate = c.candidate
  now : c₁.now = c.now
  started_at : c₁.started_at = c.now
  next_at_unreached : rch c.now c₁.next_at = false

/-- The fields the timers read after `Client.start`. -/
theorem start_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.start asRef cl inst EInst c entropy = ok c₁) :
    StartPost c c₁ := by
  unfold Client.start at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a, rfl⟩ := clear_offers_post asRef cl inst _ c₂ hc₂
  obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨x, ei, rfl⟩ := new_transaction_post asRef cl inst EInst _ c₃ entropy hc₃
  obtain ⟨o, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨c₄, hc₄, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨t, ei2, rfl, ht⟩ := schedule_retry_post asRef cl inst EInst _ c₁ entropy h
  cases o with
  | none =>
    obtain ⟨i, -, hc₄⟩ := bind_ok_inv _ _ _ hc₄
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ c₄ _ hc₄
    exact {
      phase := Or.inl rfl
      offer_count := rfl
      lease := rfl
      candidate := rfl
      now := rfl
      started_at := rfl
      next_at_unreached := rch_some_false _ _ ht
    }
  | some addr =>
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ c₄ _ hc₄
    exact {
      phase := Or.inr rfl
      offer_count := rfl
      lease := rfl
      candidate := rfl
      now := rfl
      started_at := rfl
      next_at_unreached := rch_some_false _ _ ht
    }

/-- Offers kept, or none left. -/
def OffersKept (c c₁ : Client B M V D W S OFFERS OUT) : Prop :=
  (c₁.offer_count = c.offer_count ∧ c₁.choose_at = c.choose_at) ∨ c₁.offer_count = 0#usize

/-- Timer-relevant fields after `Client.prepare_discover`. -/
structure PrepareDiscoverPost (c c₁ : Client B M V D W S OFFERS OUT) : Prop where
  phase : c₁.phase = c.phase
  lease : c₁.lease = c.lease
  candidate : c₁.candidate = c.candidate
  now : c₁.now = c.now
  started_at : c₁.started_at = c.started_at
  next_at : c₁.next_at = c.next_at
  offers_kept : OffersKept c c₁

theorem prepare_discover_post (c c₁ : Client B M V D W S OFFERS OUT) (old : U32)
    (h : Client.prepare_discover asRef cl inst c old = ok c₁) :
    PrepareDiscoverPost c c₁ := by
  unfold Client.prepare_discover at h
  split at h
  · obtain ⟨i, -, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a, rfl⟩ := clear_offers_post asRef cl inst _ c₂ hc₂
    simp only [Result.ok.injEq] at h
    subst h
    exact {
      phase := rfl, lease := rfl, candidate := rfl, now := rfl,
      started_at := rfl, next_at := rfl, offers_kept := Or.inr rfl
    }
  · simp only [Result.ok.injEq] at h
    subst h
    exact {
      phase := rfl, lease := rfl, candidate := rfl, now := rfl,
      started_at := rfl, next_at := rfl, offers_kept := Or.inl ⟨rfl, rfl⟩
    }

/-- Timer-relevant fields after `Client.retry_send` or `Client.retry`. -/
structure RetryPost (c c₁ : Client B M V D W S OFFERS OUT) : Prop where
  phase : c₁.phase = c.phase
  lease : c₁.lease = c.lease
  candidate : c₁.candidate = c.candidate
  now : c₁.now = c.now
  started_at : c₁.started_at = c.started_at
  next_at_unreached : rch c.now c₁.next_at = false
  offers_kept : OffersKept c c₁

theorem retry_send_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (old : U32)
    (h : Client.retry_send asRef cl inst EInst c entropy old = ok c₁) :
    RetryPost c c₁ := by
  unfold Client.retry_send at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  have key : c₂ = c ∨ Client.prepare_discover asRef cl inst c old = ok c₂ := by
    cases hp : c.phase <;> simp only [hp, Result.ok.injEq] at hc₂ <;>
      first
      | exact Or.inl hc₂.symm
      | exact Or.inr hc₂
  have h2 : PrepareDiscoverPost c c₂ := by
    rcases key with rfl | hpd
    · exact {
        phase := rfl, lease := rfl, candidate := rfl, now := rfl,
        started_at := rfl, next_at := rfl, offers_kept := Or.inl ⟨rfl, rfl⟩
      }
    · exact prepare_discover_post asRef cl inst c c₂ old hpd
  obtain ⟨r, -, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Backoff k =>
    obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ c₃ _ hc₃
    obtain ⟨t, ei, rfl, ht⟩ := schedule_retry_post asRef cl inst EInst _ c₁ entropy h
    exact {
      phase := h2.phase, lease := h2.lease, candidate := h2.candidate, now := h2.now,
      started_at := h2.started_at,
      next_at_unreached := by rw [← h2.now]; exact rch_some_false _ _ ht,
      offers_kept := h2.offers_kept
    }
  | Renewal k tg =>
    obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ c₃ _ hc₃
    obtain ⟨na, rfl, hna⟩ := schedule_renewal_post asRef cl inst _ c₁ _ h
    exact {
      phase := h2.phase, lease := h2.lease, candidate := h2.candidate, now := h2.now,
      started_at := h2.started_at,
      next_at_unreached := by rw [← h2.now]; exact hna,
      offers_kept := h2.offers_kept
    }
  | Nothing =>
    simp only [Result.ok.injEq] at h
    subst h
    exact {
      phase := h2.phase, lease := h2.lease, candidate := h2.candidate, now := h2.now,
      started_at := h2.started_at, next_at_unreached := rfl, offers_kept := h2.offers_kept
    }

theorem retry_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.retry asRef cl inst EInst c entropy = ok c₁) :
    RetryPost c c₁ := by
  unfold Client.retry at h
  obtain ⟨x, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨u, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i1, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i2, -, h⟩ := bind_ok_inv _ _ _ h
  have hr := retry_send_post asRef cl inst EInst _ c₁ entropy _ h
  exact {
    phase := hr.phase, lease := hr.lease, candidate := hr.candidate, now := hr.now,
    started_at := hr.started_at, next_at_unreached := hr.next_at_unreached,
    offers_kept := hr.offers_kept
  }

theorem may_fall_back_post (c : Client B M V D W S OFFERS OUT)
    (h : Client.may_fall_back asRef cl inst c = ok true) :
    ∃ l, c.remembered = some l ∧ rch c.now l.expires = false := by
  unfold Client.may_fall_back at h
  cases hr : c.remembered with
  | none => simp [hr] at h
  | some l =>
    simp only [hr, reached_eq, bind_ok, Result.ok.injEq] at h
    refine ⟨l, rfl, ?_⟩
    cases hx : rch c.now l.expires <;> simp_all

/-- Timer-relevant fields after `Client.fall_back`. -/
structure FallBackPost (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B) : Prop where
  phase : c₁.phase = .Bound
  lease_copy : ∃ l', c₁.lease = some l' ∧ l'.expires = l.expires ∧ l'.t1 = l.t1 ∧ l'.t2 = l.t2
  candidate : c₁.candidate = c.candidate
  now : c₁.now = c.now
  started_at : c₁.started_at = c.started_at
  next_at : c₁.next_at = none

theorem fall_back_post (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hr : c.remembered = some l) (h : Client.fall_back asRef cl inst c = ok c₁) :
    FallBackPost c c₁ l := by
  unfold Client.fall_back at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv _ _ _ h
  unfold Client.remembered_copy at ho
  rw [hr] at ho
  obtain ⟨l1, hl1, ho⟩ := bind_ok_inv _ _ _ ho
  simp only [Result.ok.injEq] at ho
  subst ho
  unfold Lease.Insts.CoreCloneClone.clone at hl1
  obtain ⟨cf, -, hl1⟩ := bind_ok_inv _ _ _ hl1
  simp only [Result.ok.injEq] at hl1
  subst hl1
  obtain ⟨cf', -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₂ _ hc₂
  simp only [Result.ok.injEq] at h
  subst h
  exact {
    phase := rfl
    lease_copy := ⟨_, rfl, rfl, ⟨rfl, rfl⟩⟩
    candidate := rfl
    now := rfl
    started_at := rfl
    next_at := rfl
  }

/-- Timer-relevant fields after `Client.give_up_inform`. -/
structure GiveUpInformPost (c c₁ : Client B M V D W S OFFERS OUT) : Prop where
  phase : c₁.phase = .Informed
  lease : c₁.lease = c.lease
  candidate : c₁.candidate = c.candidate
  now : c₁.now = c.now
  started_at : c₁.started_at = c.started_at
  next_at : c₁.next_at = none

theorem give_up_inform_post (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.give_up_inform asRef cl inst c = ok c₁) :
    GiveUpInformPost c c₁ := by
  unfold Client.give_up_inform at h
  obtain ⟨a, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨d, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₁ _ h
  exact {
    phase := rfl, lease := rfl, candidate := rfl, now := rfl, started_at := rfl, next_at := rfl
  }

/-- Timer-relevant fields when `Client.give_up` falls back to a remembered lease. -/
structure GiveUpFallBackPost (c c₁ : Client B M V D W S OFFERS OUT) : Prop where
  lease_saved : ∃ l, c.remembered = some l ∧ rch c.now l.expires = false ∧ FallBackPost c c₁ l

/-- What `Client.give_up` leaves: the defaults of an INFORM, the remembered
lease of a reboot, or a restart. -/
theorem give_up_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.give_up asRef cl inst EInst c entropy = ok c₁) :
    GiveUpInformPost c c₁ ∨ GiveUpFallBackPost c c₁ ∨ RestartPost c c₁ := by
  unfold Client.give_up at h
  cases hp : c.phase <;> simp only [hp] at h
  case Rebooting =>
    obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (Or.inr (fail_post asRef cl inst EInst c c₁ entropy h))
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨l, hr, hx⟩ := may_fall_back_post asRef cl inst c hb
      exact Or.inr (Or.inl { lease_saved := ⟨l, hr, hx, fall_back_post asRef cl inst c c₁ l hr h⟩ })
  case Informing => exact Or.inl (give_up_inform_post asRef cl inst c c₁ h)
  all_goals exact Or.inr (Or.inr (fail_post asRef cl inst EInst c c₁ entropy h))

/-- `Client.fire_ordinary` that fired ran the timer's code. -/
theorem fire_ordinary_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (true, c₁)) :
    (t = .Choose ∧ ((∃ row, Client.choose asRef cl inst EInst c entropy row = ok c₁) ∨
      c₁ = { c with choose_at := none })) ∨
    (t = .Start ∧ Client.start asRef cl inst EInst c entropy = ok c₁) ∨
    (t = .Retry ∧ Client.retry asRef cl inst EInst c entropy = ok c₁) ∨
    ((t ≠ .Choose ∧ t ≠ .Start ∧ t ≠ .Retry) ∧
      Client.give_up asRef cl inst EInst c entropy = ok c₁) := by
  unfold Client.fire_ordinary at h
  obtain ⟨b, -, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    cases t <;>
      first
      | (obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
         simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
         subst h
         first
         | exact Or.inr (Or.inr (Or.inr ⟨⟨by simp, by simp, by simp⟩, hc₂⟩))
         | exact Or.inr (Or.inl ⟨rfl, hc₂⟩)
         | exact Or.inr (Or.inr (Or.inl ⟨rfl, hc₂⟩)))
      | (obtain ⟨row, -, h⟩ := bind_ok_inv _ _ _ h
         split at h
         · obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
           simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
           subst h
           exact Or.inl ⟨rfl, Or.inl ⟨row, hc₂⟩⟩
         · simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
           subst h
           exact Or.inl ⟨rfl, Or.inr rfl⟩)

end Parts

end DhcpClientTimers

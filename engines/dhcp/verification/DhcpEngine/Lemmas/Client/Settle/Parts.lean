import DhcpEngine.Effect.Client.Choose
import DhcpEngine.Effect.Client.Emit
import DhcpEngine.Effect.Client.PrepareDiscover
import DhcpEngine.Effect.Client.RetrySend
import DhcpEngine.Effect.Client.Retry
import DhcpEngine.Effect.Client.Start
import DhcpEngine.Effect.Client.GiveUp
import DhcpEngine.Effect.Client.GiveUpInform
import DhcpEngine.Effect.Client.LeaseClone
import DhcpEngine.Effect.Client.RememberedCopy
import DhcpEngine.Effect.Client.FallBack
import DhcpEngine.Effect.Client.MayFallBack
import DhcpEngine.Effect.Client.Fail
import DhcpEngine.Lemmas.Client.TimerOf
import DhcpEngine.Effect.Client.BeginRenewal
import DhcpEngine.Effect.Client.Expire
import DhcpEngine.Effect.Client.Notice
import DhcpEngine.Effect.Client.Push
import DhcpEngine.Effect.Client.ScheduleRenewal
import DhcpEngine.Effect.Client.FireOrdinary
import DhcpEngine.Effect.Client.NewTransaction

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
  rw [(DhcpEffect.retry_center_effect a i).mp h]
  exact (DhcpEffect.retryCenter_bounds a.val).1

theorem push_post (c c₁ : Client B M V D W S OFFERS OUT) (item : Output B)
    (h : Client.push asRef cl inst c item = ok c₁) : ∃ q, c₁ = { c with outputs := q } := by
  obtain ⟨-, q, -, rfl⟩ := (DhcpEffect.push_effect asRef cl inst c item c₁).mp h
  exact ⟨q, rfl⟩

theorem notice_post (c c₁ : Client B M V D W S OFFERS OUT) (n : Notice B)
    (h : Client.notice asRef cl inst c n = ok c₁) : ∃ q, c₁ = { c with outputs := q } := by
  rw [DhcpEffect.notice_eq] at h
  exact push_post asRef cl inst c c₁ _ h

theorem emit_post (c c₁ : Client B M V D W S OFFERS OUT) (k : Kind)
    (h : Client.emit asRef cl inst c k = ok c₁) :
    ∃ ds q, c₁ = { c with discover_sent := ds, outputs := q } := by
  obtain ⟨send, -, h⟩ := (DhcpEffect.emit_effect asRef cl inst c k c₁).mp h
  obtain ⟨q, rfl⟩ := push_post asRef cl inst _ c₁ _ h
  cases k <;> first | exact ⟨true, q, rfl⟩ | exact ⟨c.discover_sent, q, rfl⟩

theorem clear_offers_post (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.clear_offers asRef cl inst c = ok c₁) :
    ∃ a, c₁ = { c with offer_count := 0#usize, offers := a } := by
  have ha := DhcpEngineSend.clear_offers_eq asRef cl inst c
  generalize Array.repeat OFFERS none = a at ha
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
  cases (DhcpEffect.restart_effect asRef cl inst EInst c entropy d c₁).mp h with
  | @run j at_ index cleared hj fits hat hidx hc =>
    have ha := DhcpEngineSend.clear_offers_eq asRef cl inst { c with
      next_at := some at_, phase := Phase.Init, entropy_index := index,
      lease := none, candidate := none, chosen := none, remembered := none }
    generalize Array.repeat OFFERS none = a at ha
    rw [ha] at hc
    obtain rfl := DhcpEffect.ok_inj hc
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
  obtain ⟨c₂, hc₂, h⟩ :=
    (DhcpEffect.expire_effect asRef cl inst EInst _ _ _ _).mp h
  obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₂ _ hc₂
  have hr := restart_post asRef cl inst EInst _ c₁ entropy _ h
  exact {
    phase := hr.phase, lease := hr.lease, candidate := hr.candidate, now := hr.now,
    started_at := hr.started_at, next_at_unreached := hr.next_at_unreached
  }

theorem fail_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.fail asRef cl inst EInst c entropy = ok c₁) :
    RestartPost c c₁ := by
  obtain ⟨c₂, hc₂, h⟩ := (DhcpEffect.fail_effect asRef cl inst EInst c entropy c₁).mp h
  obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₂ _ hc₂
  have hr := restart_post asRef cl inst EInst _ c₁ entropy _ h
  exact {
    phase := hr.phase, lease := hr.lease, candidate := hr.candidate, now := hr.now,
    started_at := hr.started_at, next_at_unreached := hr.next_at_unreached
  }

theorem schedule_retry_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.schedule_retry asRef cl inst EInst c entropy = ok c₁) :
    ∃ t ei, c₁ = { c with next_at := some t, entropy_index := ei } ∧ c.now.val < t.val := by
  obtain ⟨t, ei, e, hlt, -⟩ :=
    DhcpEffect.ScheduleRetryRun.later EInst
      ((DhcpEffect.schedule_retry_effect asRef cl inst EInst c entropy c₁).mp h)
  exact ⟨t, ei, e, hlt⟩

theorem schedule_renewal_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (tg : Option U64) (h : Client.schedule_renewal asRef cl inst EInst c entropy tg = ok c₁) :
    ∃ t ei, c₁ = { c with next_at := some t, entropy_index := ei } ∧ c.now.val < t.val := by
  obtain ⟨t, ei, e, hlt, -⟩ := DhcpEffect.schedule_renewal_reads asRef cl inst EInst h
  exact ⟨t, ei, e, hlt⟩

theorem select_xid_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (x : U32)
    (h : Client.select_xid asRef cl inst EInst c entropy = ok (x, c₁)) :
    ∃ ei, c₁ = { c with last_xid := some x, entropy_index := ei } := by
  obtain ⟨ei, e, -, -⟩ := DhcpEffect.select_xid_reads asRef cl inst EInst h
  exact ⟨ei, e⟩

theorem new_transaction_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.new_transaction asRef cl inst EInst c entropy = ok c₁) :
    ∃ x ei, c₁ = { c with
      xid := x, last_xid := some x, entropy_index := ei, tries := 1#u64, request_at := c.now } := by
  obtain ⟨x, ei, ⟨e, -, -⟩⟩ := DhcpEffect.new_transaction_reads asRef cl inst EInst h
  exact ⟨x, ei, e⟩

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
    (l : Lease B) (_hl : c.lease = some l)
    (h : Client.begin_renewal asRef cl inst EInst c entropy rb = ok c₁) :
    BeginRenewalPost c c₁ rb := by
  rw [DhcpEffect.begin_renewal_eq] at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨x, ei, rfl⟩ := new_transaction_post asRef cl inst EInst _ c₂ entropy hc₂
  obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ c₃ _ hc₃
  obtain ⟨t, ei2, rfl, ht⟩ := schedule_renewal_post asRef cl inst EInst _ c₁ entropy _ h
  exact {
    phase := rfl
    lease := rfl
    candidate := rfl
    now := rfl
    started_at := by
      show DhcpEffect.renewStart c rb = c.started_at ∨ DhcpEffect.renewStart c rb = c.now
      unfold DhcpEffect.renewStart
      split
      · cases rb
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inr rfl
    next_at_unreached := rch_some_false _ _ ht
  }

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
  cases (DhcpEffect.choose_effect asRef cl inst EInst c entropy row c₁).mp h with
  | run ho hc hc₂ h =>
  obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ _ _ hc₂
  obtain ⟨t, ei, rfl, ht⟩ := schedule_retry_post asRef cl inst EInst _ _ entropy h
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
  cases (DhcpEffect.start_effect asRef cl inst EInst c entropy c₁).mp h with
  | discover hc₂ hc₃ ho hi hc₄ h =>
    obtain ⟨a, rfl⟩ := clear_offers_post asRef cl inst _ _ hc₂
    obtain ⟨x, ei, rfl⟩ := new_transaction_post asRef cl inst EInst _ _ entropy hc₃
    obtain ⟨t, ei2, rfl, ht⟩ := schedule_retry_post asRef cl inst EInst _ _ entropy h
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ _ _ hc₄
    exact {
      phase := Or.inl rfl
      offer_count := rfl
      lease := rfl
      candidate := rfl
      now := rfl
      started_at := rfl
      next_at_unreached := rch_some_false _ _ ht
    }
  | reboot hc₂ hc₃ ho hc₄ h =>
    obtain ⟨a, rfl⟩ := clear_offers_post asRef cl inst _ _ hc₂
    obtain ⟨x, ei, rfl⟩ := new_transaction_post asRef cl inst EInst _ _ entropy hc₃
    obtain ⟨t, ei2, rfl, ht⟩ := schedule_retry_post asRef cl inst EInst _ _ entropy h
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ _ _ hc₄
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
  cases (DhcpEffect.prepare_discover_effect asRef cl inst c old c₁).mp h with
  | fresh hx hs hc₂ =>
    obtain ⟨a, rfl⟩ := clear_offers_post asRef cl inst _ _ hc₂
    generalize BROADCAST = _b
    exact {
      phase := rfl, lease := rfl, candidate := rfl, now := rfl,
      started_at := rfl, next_at := rfl, offers_kept := Or.inr rfl
    }
  | same hx =>
    generalize BROADCAST = _b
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
  have prep : ∀ {c₂ : Client B M V D W S OFFERS OUT},
      DhcpEffect.RetryPrepared asRef cl inst c old c₂ → PrepareDiscoverPost c c₂ := by
    intro c₂ p
    cases p with
    | selecting hp hpd => exact prepare_discover_post asRef cl inst c _ old hpd
    | other hne =>
      exact {
        phase := rfl, lease := rfl, candidate := rfl, now := rfl,
        started_at := rfl, next_at := rfl, offers_kept := Or.inl ⟨rfl, rfl⟩
      }
  cases (DhcpEffect.retry_send_effect asRef cl inst EInst c entropy old c₁).mp h with
  | backoff p hr hc₃ h =>
    have h2 := prep p
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ _ _ hc₃
    obtain ⟨t, ei, rfl, ht⟩ := schedule_retry_post asRef cl inst EInst _ _ entropy h
    exact {
      phase := h2.phase, lease := h2.lease, candidate := h2.candidate, now := h2.now,
      started_at := h2.started_at,
      next_at_unreached := by rw [← h2.now]; exact rch_some_false _ _ ht,
      offers_kept := h2.offers_kept
    }
  | renewal p hr hc₃ h =>
    have h2 := prep p
    obtain ⟨ds, q, rfl⟩ := emit_post asRef cl inst _ _ _ hc₃
    obtain ⟨t, ei, rfl, ht⟩ := schedule_renewal_post asRef cl inst EInst _ _ entropy _ h
    exact {
      phase := h2.phase, lease := h2.lease, candidate := h2.candidate, now := h2.now,
      started_at := h2.started_at,
      next_at_unreached := by rw [← h2.now]; exact rch_some_false _ _ ht,
      offers_kept := h2.offers_kept
    }
  | nothing p hr =>
    have h2 := prep p
    exact {
      phase := h2.phase, lease := h2.lease, candidate := h2.candidate, now := h2.now,
      started_at := h2.started_at, next_at_unreached := rfl, offers_kept := h2.offers_kept
    }

theorem retry_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E)
    (h : Client.retry asRef cl inst EInst c entropy = ok c₁) :
    RetryPost c c₁ := by
  cases (DhcpEffect.retry_effect asRef cl inst EInst c entropy c₁).mp h with
  | run hx hu hi hi1 hi2 h =>
  have hr := retry_send_post asRef cl inst EInst _ _ entropy _ h
  exact {
    phase := hr.phase, lease := hr.lease, candidate := hr.candidate, now := hr.now,
    started_at := hr.started_at, next_at_unreached := hr.next_at_unreached,
    offers_kept := hr.offers_kept
  }

theorem may_fall_back_post (c : Client B M V D W S OFFERS OUT)
    (h : Client.may_fall_back asRef cl inst c = ok true) :
    ∃ l, c.remembered = some l ∧ rch c.now l.expires = false := by
  obtain ⟨l, hl⟩ := DhcpEffect.may_fall_back_true asRef cl inst c h
  have he := hl.unexpired
  rw [reached_eq] at he
  exact ⟨l, hl.remembered, DhcpEffect.ok_inj he⟩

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
  cases (DhcpEffect.fall_back_effect asRef cl inst c c₁).mp h with
  | none ho =>
    cases (DhcpEffect.remembered_copy_effect asRef cl inst c none).mp ho with
    | none hr' => rw [hr] at hr'; cases hr'
  | @some l1 cf' c₂ ho hcf hc₂ =>
    cases (DhcpEffect.remembered_copy_effect asRef cl inst c (some l1)).mp ho with
    | some hr' hl1 =>
      rw [hr] at hr'
      cases hr'
      obtain ⟨cf, -, rfl⟩ := (DhcpEffect.lease_clone_effect cl l l1).mp hl1
      obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₂ _ hc₂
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
  cases (DhcpEffect.give_up_inform_effect asRef cl inst c c₁).mp h with
  | run _ _ notice =>
    obtain ⟨q, rfl⟩ := notice_post asRef cl inst _ c₁ _ notice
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
  cases (DhcpEffect.give_up_effect asRef cl inst EInst c entropy c₁).mp h with
  | inform hp h => exact Or.inl (give_up_inform_post asRef cl inst c c₁ h)
  | fall_back hp hb h =>
    obtain ⟨l, hr, hx⟩ := may_fall_back_post asRef cl inst c hb
    exact Or.inr (Or.inl { lease_saved := ⟨l, hr, hx, fall_back_post asRef cl inst c c₁ l hr h⟩ })
  | reboot_fail hp hb h => exact Or.inr (Or.inr (fail_post asRef cl inst EInst c c₁ entropy h))
  | fail hr hi h => exact Or.inr (Or.inr (fail_post asRef cl inst EInst c c₁ entropy h))

/-- `Client.fire_ordinary` that fired ran the timer's code. -/
theorem fire_ordinary_post (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (true, c₁)) :
    (t = .Choose ∧ ((∃ row, Client.choose asRef cl inst EInst c entropy row = ok c₁) ∨
      c₁ = { c with choose_at := none })) ∨
    (t = .Start ∧ Client.start asRef cl inst EInst c entropy = ok c₁) ∨
    (t = .Retry ∧ Client.retry asRef cl inst EInst c entropy = ok c₁) ∨
    ((t ≠ .Choose ∧ t ≠ .Start ∧ t ≠ .Retry) ∧
      Client.give_up asRef cl inst EInst c entropy = ok c₁) := by
  obtain ⟨-, hm⟩ := DhcpClientStart.fire_ordinary_true asRef cl inst EInst entropy c c₁ t h
  cases t
  case Choose =>
    obtain ⟨row, -, hr | ⟨-, e⟩⟩ := hm
    · exact Or.inl ⟨rfl, Or.inl ⟨row, hr.2⟩⟩
    · exact Or.inl ⟨rfl, Or.inr e⟩
  case Start => exact Or.inr (Or.inl ⟨rfl, hm⟩)
  case Retry => exact Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩))
  all_goals exact Or.inr (Or.inr (Or.inr ⟨⟨by simp, by simp, by simp⟩, hm⟩))

end Parts

end DhcpClientTimers

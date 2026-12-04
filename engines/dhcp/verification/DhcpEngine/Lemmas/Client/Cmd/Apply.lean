import DhcpEngine.Lemmas.Client.Cmd.Code
import DhcpEngine.Lemmas.Client.Settle

/-! # What the commands leave

Per-function specs of `Client.apply` and the code its five commands run
(`boot`, `start_inform`, `begin_renewal`, `release`, `schedule_retry`),
each read from a call that returned `ok`: the client after it, field by
field. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientTimers (add_ok sub_ok bind_ok_inv)

namespace DhcpClientView

/-- A lease `times_ok` accepts meets `TimesOk`. -/
theorem timesOk_of_ordered {B : Type} (l : Lease B)
    (h : times_ok l.t1 l.t2 l.expires = ok true) : TimesOk l := by
  obtain ⟨r, hr, hiff⟩ := DhcpEngineValues.times_ok_spec l.t1 l.t2 l.expires
  rw [h, Result.ok.injEq] at hr
  subst hr
  have hok := hiff.mp rfl
  unfold TimesOk
  simpa [leaseOf] using hok

section Apply

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.schedule_retry` that returned `ok`: the retransmission moment
is the backoff center for the try less one second plus the bounded draw
at the client's index, and the index moves past it. -/
theorem schedule_retry_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.schedule_retry asRef cl inst EInst c entropy = ok c₁) :
    ∃ t ei x, c₁ = { c with next_at := some t, entropy_index := ei } ∧
      ei.val = c.entropy_index.val + 1 ∧
      EInst.bounded entropy c.entropy_index 2000#u64 = ok x ∧
      t.val = c.now.val + retryCenter (c.tries.val - 1) - 1000 + min x.val 2000 := by
  unfold Client.schedule_retry at h
  obtain ⟨att, hatt, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨j, hj, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i, hi, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv _ _ _ h
  simp only [Result.ok.injEq] at h
  unfold draw at hj
  obtain ⟨x, hx, hj⟩ := bind_ok_inv _ _ _ hj
  have hjv : j.val = min x.val 2000 := by
    by_cases hgt : x > 2000#u64
    · simp only [hgt, ↓reduceIte, Result.ok.injEq] at hj
      subst hj
      have := (UScalar.lt_equiv _ _).1 hgt
      have h2000 : (2000#u64).val = 2000 := rfl
      rw [h2000] at this ⊢
      omega
    · simp only [hgt, ↓reduceIte, Result.ok.injEq] at hj
      subst hj
      have : ¬ (2000 < x.val) := fun hlt => hgt ((UScalar.lt_equiv _ _).2 hlt)
      have h2000 : (2000#u64).val = 2000 := rfl
      omega
  have hattv : att.val = c.tries.val - 1 := by
    by_cases h0 : c.tries = 0#u64
    · simp only [h0, ↓reduceIte, Result.ok.injEq] at hatt
      subst hatt
      have : c.tries.val = 0 := by rw [h0]; rfl
      rw [this]; rfl
    · simp only [h0, ↓reduceIte] at hatt
      have := sub_ok hatt
      have h1 : (1#u64).val = 1 := rfl
      omega
  obtain ⟨cv, hcv, hcvv, ⟨-, -⟩⟩ := DhcpEngineSend.retry_center_spec att
  rw [hcv, Result.ok.injEq] at hi
  have e1 := add_ok hi1
  have e2 := sub_ok hi2
  have e3 := add_ok hi3
  have e4 := add_ok hi4
  have h1000 : (1000#u64).val = 1000 := rfl
  have h1 : (1#u64).val = 1 := rfl
  refine ⟨i3, i4, x, ⟨h.symm, by rw [e4, h1], hx, ?_⟩⟩
  have hc : i.val = retryCenter (c.tries.val - 1) := by
    rw [← hi, hcvv, hattv]; rfl
  rw [e3, hjv, ← hc]
  omega

/-- `Client.boot` that returned `ok`: a restart with no 'xid' picked, then,
when the saved lease's times are in order, its server a host address and no
DHCPNAK refused a remembered address, INIT-REBOOT with it at once
(`rb`). -/
theorem boot_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (saved : Option (Lease B))
    (hn : c.now.val ≤ 2 ^ 62) (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.boot asRef cl inst EInst c entropy saved = ok c₁) :
    ∃ (rb : Bool), ∃ t ei' a, c₁ = { c with
        last_xid := none,
        next_at := if rb then some c.now else some t,
        choose_at := none,
        phase := if rb then Phase.InitReboot else Phase.Init,
        entropy_index := ei',
        tries := 0#u64,
        known_tried := false,
        inform_address := none,
        offer_count := 0#usize,
        lease := none,
        candidate := none,
        chosen := none,
        remembered := if rb then saved else none,
        offers := a } ∧
      ei'.val = c.entropy_index.val + 1 ∧
      c.now.val + 1000 ≤ t.val ∧
      (rb = true → ∃ l, saved = some l ∧ TimesOk l ∧
        Dhcp.hostAddress (ofU32 l.server) = true ∧ c.reboot_rejected = false) := by
  unfold Client.boot at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨t, ei', a, ⟨rfl, hei, ht1, -⟩⟩ :=
    restart_of_ok asRef cl inst EInst entropy { c with last_xid := none } c₂ 0#u64
      (by exact hn) (show c.entropy_index.val ≤ 2 ^ 62 + 16 by omega) (show (0#u64).val ≤ 10000 by decide) hc₂
  have h0 : (0#u64).val = 0 := rfl
  cases saved with
  | none =>
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨false, t, ei', ⟨a, rfl, hei, ⟨by simpa [h0] using ht1, fun h => by cases h⟩⟩⟩
  | some l =>
    obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b1, hb1, h⟩ := bind_ok_inv _ _ _ h
    rw [DhcpEngineValues.host_address_spec, Result.ok.injEq] at hb1
    by_cases hc : (b && b1) && ¬ c.reboot_rejected
    · simp only [hc, ↓reduceIte, Result.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hbt, hb1t⟩, hrej⟩ := hc
      subst hbt
      refine ⟨true, t, ei', ⟨a, rfl, hei, ⟨by simpa [h0] using ht1, fun _ =>
        ⟨l, rfl, timesOk_of_ordered l hb, ⟨hb1.trans hb1t, ?_⟩⟩⟩⟩⟩
      simpa using hrej
    · simp only [hc, ↓reduceIte, Bool.false_eq_true, Result.ok.injEq] at h
      subst h
      exact ⟨false, t, ei', ⟨a, rfl, hei, ⟨by simpa [h0] using ht1, fun h => by cases h⟩⟩⟩

/-- `Client.apply` with `Boot` answered `Consumed`: a stopped client booted. -/
theorem apply_boot_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (saved : Option (Lease B))
    (h : Client.apply asRef cl inst EInst c entropy (.Boot saved) = ok (.Consumed, c₁)) :
    c.phase = .Stopped ∧ Client.boot asRef cl inst EInst c entropy saved = ok c₁ := by
  unfold Client.apply at h
  cases hp : c.phase <;> simp only [hp, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq,
    false_and] at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  exact ⟨rfl, h.2 ▸ hc₂⟩

/-- `Client.apply` with `NetworkChanged` answered `Consumed`: the lease (if
any) is dropped with a notice that its address is no longer used, then the
client boots with it. -/
theorem apply_network_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.apply asRef cl inst EInst c entropy .NetworkChanged = ok (.Consumed, c₁)) :
    (c.lease = none ∧ Client.boot asRef cl inst EInst c entropy none = ok c₁) ∨
      (∃ l c', c.lease = some l ∧
        Client.notice asRef cl inst { c with lease := none }
          (.StopAddress l.configuration.address) = ok c' ∧
        Client.boot asRef cl inst EInst c' entropy (some l) = ok c₁) := by
  unfold Client.apply at h
  simp only [core.option.Option.take] at h
  cases hl : c.lease with
  | none =>
    simp only [hl, bind_ok, uncurry_apply_pair] at h
    rw [DhcpClientTimers.with_lease_self' c none hl] at h
    obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨rfl, h.2 ▸ hc₂⟩
  | some l =>
    simp only [hl] at h
    obtain ⟨⟨c₂, sv⟩, hm, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨c₃, hc₃, hm⟩ := bind_ok_inv _ _ _ hm
    simp only [Result.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [uncurry_apply_pair] at h
    obtain ⟨c₄, hc₄, h⟩ := bind_ok_inv _ _ _ h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨l, c₃, rfl, ⟨hc₃, h.2 ▸ hc₄⟩⟩

/-- `Client.apply` with `Inform` answered `Consumed`: a stopped client
starts an INFORM exchange for a host address. -/
theorem apply_inform_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (addr : U32)
    (h : Client.apply asRef cl inst EInst c entropy (.Inform addr) = ok (.Consumed, c₁)) :
    c.phase = .Stopped ∧ Dhcp.hostAddress (ofU32 addr) = true ∧
      Client.start_inform asRef cl inst EInst c entropy addr = ok c₁ := by
  unfold Client.apply at h
  cases hp : c.phase <;> simp only [hp, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq,
    false_and] at h
  rw [DhcpEngineValues.host_address_spec, bind_ok] at h
  by_cases hb : Dhcp.hostAddress (UInt32.ofNat addr.val) = true
  · simp only [hb, ↓reduceIte] at h
    obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, hb, h.2 ▸ hc₂⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq,
      reduceCtorEq, false_and] at h

/-- `Client.apply` with `RenewEarly` answered `Consumed`: a BOUND client
with a lease begins renewing. -/
theorem apply_renew_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.apply asRef cl inst EInst c entropy .RenewEarly = ok (.Consumed, c₁)) :
    c.phase = .Bound ∧ c.lease.isSome = true ∧
      Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁ := by
  unfold Client.apply at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  unfold Client.renewable at hb
  have hbt : b = true := by
    cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq,
        reduceCtorEq, false_and] at h
  subst hbt
  simp only [↓reduceIte] at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  refine ⟨?_, ?_, h.2 ▸ hc₂⟩ <;>
    cases hp : c.phase <;> simp only [hp, Result.ok.injEq] at hb <;>
    (try cases hb) <;> (cases hl : c.lease <;> simp_all)

/-- `Client.apply` with `Release` answered `Consumed`: a client with a lease
releases it. -/
theorem apply_release_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.apply asRef cl inst EInst c entropy .Release = ok (.Consumed, c₁)) :
    (∃ l, c.lease = some l) ∧ Client.release asRef cl inst EInst c entropy = ok c₁ := by
  unfold Client.apply at h
  cases hl : c.lease with
  | none =>
    simp only [hl, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
  | some l =>
    simp only [hl] at h
    obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨⟨l, rfl⟩, h.2 ▸ hc₂⟩

/-- A quiet client's lease has not expired. -/
theorem quiet_lease (entropy : E) (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (hq : Quiet asRef cl inst EInst entropy c)
    (hl : c.lease = some l) :
    Dhcp.ltT (some c.now.val) (leaseOf l).expiry = true := by
  cases hr : DhcpClientTimers.rch c.now l.expires with
  | true =>
    have ht : DhcpClientTimers.timerOf c = some .Expire := by
      simp [DhcpClientTimers.timerOf, hl, hr]
    have := DhcpClientTimers.fire_lease_true asRef cl inst EInst entropy c c _ hs ht rfl false hq
    cases this
  | false =>
    cases he : l.expires with
    | none => simp [leaseOf, he, Dhcp.ltT]
    | some x =>
      have hnot : ¬ (x.val ≤ c.now.val) := by
        intro hle
        have := (DhcpClientTimers.rch_iff c.now l.expires).2 ⟨x, he, hle⟩
        rw [hr] at this; cases this
      simp [leaseOf, he, Dhcp.ltT]
      omega

end Apply

end DhcpClientView

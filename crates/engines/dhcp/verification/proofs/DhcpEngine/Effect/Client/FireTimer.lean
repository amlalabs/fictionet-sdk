import FictionetEngineDhcp.Groups.Client_fire_ordinary
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_expire
import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import FictionetEngineDhcp.Groups.Client_begin_renewal
import DhcpEngine.Effect.Client.Timer
import DhcpEngine.Effect.Client.FireOrdinary
import FictionetEngineDhcp.Groups.Client_fire
import FictionetEngineDhcp.Groups.Client_restart

/-! # `Client::fire`, the one place proofs read it

Form: one equation over the whole result, given `timer`'s answer
(`fire_of_timer`). `fire` runs the code of the due timer: nothing when none
is due (`fire_none_of`, `fire_eq_none`), else `fireBody` (`fire_eq_some`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The address `Client.fire` hands to an expiry. -/
def addrOf (c : Client B M O Q V W S) : core.net.ip_addr.Ipv4Addr :=
  match c.lease with
  | none => DhcpAddress.unspecified
  | some l => l.configuration.address

/-- What `Client.fire` runs for the due timer `t`. -/
def fireBody (entropy : E) (c : Client B M O Q V W S) (t : Timer) :
    Result (Bool × Client B M O Q V W S) :=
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

/-- The effect lemma of `Client::fire`: given `timer`'s answer, nothing when
no timer is due, else `fireBody`. -/
theorem fire_of_timer (entropy : E) (c : Client B M O Q V W S) (o : Option Timer)
    (ht : Client.timer asRef cl inst c = ok o) :
    Client.fire asRef cl inst EInst c entropy =
      match o with
      | none => ok (false, c)
      | some t => fireBody asRef cl inst EInst entropy c t := by
  unfold Client.fire
  cases o with
  | none => simp only [ht, bind_ok]
  | some t =>
    simp only [ht, bind_ok]
    unfold fireBody addrOf
    cases hle : c.lease <;> (simp only [bind_ok]; cases t <;> simp [with_lease_self' c _ hle])

/-- `Client.fire` with no timer due changes nothing. -/
theorem fire_none_of (entropy : E) (c : Client B M O Q V W S)
    (ht : Client.timer asRef cl inst c = ok none) :
    Client.fire asRef cl inst EInst c entropy = ok (false, c) :=
  fire_of_timer asRef cl inst EInst entropy c none ht

theorem fire_eq_none (entropy : E) (c : Client B M O Q V W S)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (ht : timerOf c = none) :
    Client.fire asRef cl inst EInst c entropy = ok (false, c) :=
  fire_none_of asRef cl inst EInst entropy c (by rw [timer_eq asRef cl inst c hs, ht])

theorem fire_eq_some (entropy : E) (c : Client B M O Q V W S) (t : Timer)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (ht : timerOf c = some t) :
    Client.fire asRef cl inst EInst c entropy = fireBody asRef cl inst EInst entropy c t :=
  fire_of_timer asRef cl inst EInst entropy c (some t) (by rw [timer_eq asRef cl inst c hs, ht])

end DhcpClientTimers

namespace DhcpClientStart

section Moved_8534

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- `Client.fire` on a start, a choice or a give-up is `Client.fire_ordinary`. -/
theorem fire_ordinary_of (entropy : E) (c : Client B M O Q V W S) (t : Timer)
    (h : Client.timer asRef cl inst c = ok (some t)) (ht : t = .Start ∨ t = .Choose ∨ t = .GiveUp) :
    Client.fire asRef cl inst EInst c entropy =
      Client.fire_ordinary asRef cl inst EInst c entropy t := by
  unfold Client.fire
  rw [h, bind_ok]
  have key : ∀ o : Option (Lease B), o = c.lease → { c with lease := o } = c :=
    fun o ho => by subst ho; rfl
  cases hc : c.lease with
  | none =>
    simp only [DhcpAddress.unspecified_eq, bind_ok, uncurry_apply_pair]
    rw [key none hc.symm]
    rcases ht with rfl | rfl | rfl <;> rfl
  | some l =>
    simp only [bind_ok, uncurry_apply_pair]
    rw [key (some l) hc.symm]
    rcases ht with rfl | rfl | rfl <;> rfl

/-- `Client.fire` on a due retransmission is `Client.fire_ordinary`. -/
theorem fire_retry_ordinary (entropy : E) (c : Client B M O Q V W S)
    (h : Client.timer asRef cl inst c = ok (some .Retry)) :
    Client.fire asRef cl inst EInst c entropy =
      Client.fire_ordinary asRef cl inst EInst c entropy .Retry := by
  unfold Client.fire
  rw [h, bind_ok]
  have key : ∀ o : Option (Lease B), o = c.lease → { c with lease := o } = c :=
    fun o ho => by subst ho; rfl
  cases hc : c.lease with
  | none =>
    simp only [DhcpAddress.unspecified_eq, bind_ok, uncurry_apply_pair]
    rw [key none hc.symm]
  | some l =>
    simp only [bind_ok, uncurry_apply_pair]
    rw [key (some l) hc.symm]

/-- `Client.fire` on a due T1 or T2 is `Client.begin_renewal`. -/
theorem fire_begin (entropy : E) (c c₁ : Client B M O Q V W S) (t : Timer) (rb : Bool)
    (ht0 : t = .Renew ∧ rb = false ∨ t = .Rebind ∧ rb = true)
    (ht : Client.timer asRef cl inst c = ok (some t))
    (h : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    Client.begin_renewal asRef cl inst EInst c entropy rb = ok c₁ := by
  have key : ∀ o : Option (Lease B), o = c.lease → { c with lease := o } = c :=
    fun o ho => by subst ho; rfl
  unfold Client.fire at h
  rw [ht, bind_ok] at h
  obtain ⟨⟨o1, address⟩, hl, h⟩ := DhcpEffect.bind_eq_ok.mp h
  rw [uncurry_apply_pair] at h
  have ho1 : o1 = c.lease := by
    cases hc : c.lease <;> rw [hc] at hl <;>
      simp only [DhcpAddress.unspecified_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hl <;>
      exact hl.1.symm
  rw [key o1 ho1] at h
  rcases ht0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨c', hb, h⟩ := DhcpEffect.bind_eq_ok.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (DhcpEffect.ok_inj h)
    exact hb
  · obtain ⟨c', hb, h⟩ := DhcpEffect.bind_eq_ok.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (DhcpEffect.ok_inj h)
    exact hb

/-- `Client.fire` answers false only with the client unchanged. -/
theorem fire_false (entropy : E) (c c₁ : Client B M O Q V W S)
    (h : Client.fire asRef cl inst EInst c entropy = ok (false, c₁)) : c₁ = c := by
  have key : ∀ o : Option (Lease B), o = c.lease → { c with lease := o } = c :=
    fun o ho => by subst ho; rfl
  unfold Client.fire at h
  obtain ⟨o, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
  cases o with
  | none => simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | some t =>
    obtain ⟨⟨o1, address⟩, hl, h⟩ := DhcpEffect.bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    have ho1 : o1 = c.lease := by
      cases hc : c.lease <;> rw [hc] at hl <;>
      simp only [DhcpAddress.unspecified_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hl <;>
        exact hl.1.symm
    rw [key o1 ho1] at h
    cases t
    case Choose | Start | Retry | GiveUp =>
      exact fire_ordinary_false asRef cl inst EInst entropy c c₁ _ h
    all_goals
      obtain ⟨c', -, h⟩ := DhcpEffect.bind_eq_ok.mp h
      cases (Prod.mk.inj (DhcpEffect.ok_inj h)).1

/-- `Client.fire` answers true only when a timer is due. -/
theorem fire_true (entropy : E) (c c₁ : Client B M O Q V W S)
    (h : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    ∃ t, Client.timer asRef cl inst c = ok (some t) := by
  unfold Client.fire at h
  obtain ⟨o, ho, h⟩ := DhcpEffect.bind_eq_ok.mp h
  cases o with
  | none => simp [Result.ok.injEq] at h
  | some t => exact ⟨t, ho⟩

end Moved_8534

end DhcpClientStart

import DhcpEngine.Effect.Client.Renewable
import DhcpEngine.Effect.Client.Boot
import DhcpEngine.Effect.Client.Apply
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
  exact DhcpEffect.schedule_retry_reads asRef cl inst EInst h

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
        nak_backoff_ms := 0#u64,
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
  have h0 : (0#u64).val = 0 := rfl
  have hrun := (DhcpEffect.boot_effect asRef cl inst EInst c entropy saved c₁).mp h
  clear h
  match hrun with
  | .fresh (restart := hc₂) =>
    obtain ⟨t, ei', a, ⟨rfl, hei, ht1, -⟩⟩ :=
      restart_of_ok asRef cl inst EInst entropy { c with last_xid := none, nak_backoff_ms := 0#u64 }
        _ 0#u64 (by exact hn) (show c.entropy_index.val ≤ 2 ^ 62 + 16 by omega)
        (show (0#u64).val ≤ 10000 by decide) hc₂
    exact ⟨false, t, ei', ⟨a, rfl, hei, ⟨by simpa [h0] using ht1, fun h => by cases h⟩⟩⟩
  | .reboot (restart := hc₂) (times := hb) (host := hb1) (accepted := hrej) =>
    obtain ⟨t, ei', a, ⟨rfl, hei, ht1, -⟩⟩ :=
      restart_of_ok asRef cl inst EInst entropy { c with last_xid := none, nak_backoff_ms := 0#u64 }
        _ 0#u64 (by exact hn) (show c.entropy_index.val ≤ 2 ^ 62 + 16 by omega)
        (show (0#u64).val ≤ 10000 by decide) hc₂
    rw [DhcpEngineValues.host_address_spec] at hb1
    exact ⟨true, t, ei', ⟨a, rfl, hei, ⟨by simpa [h0] using ht1, fun _ =>
      ⟨_, rfl, timesOk_of_ordered _ hb, ⟨DhcpEffect.ok_inj hb1, hrej⟩⟩⟩⟩⟩
  | .kept_init (restart := hc₂) .. =>
    obtain ⟨t, ei', a, ⟨rfl, hei, ht1, -⟩⟩ :=
      restart_of_ok asRef cl inst EInst entropy { c with last_xid := none, nak_backoff_ms := 0#u64 }
        _ 0#u64 (by exact hn) (show c.entropy_index.val ≤ 2 ^ 62 + 16 by omega)
        (show (0#u64).val ≤ 10000 by decide) hc₂
    exact ⟨false, t, ei', ⟨a, rfl, hei, ⟨by simpa [h0] using ht1, fun h => by cases h⟩⟩⟩

/-- `Client.apply` with `Boot` answered `Consumed`: a stopped client booted. -/
theorem apply_boot_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (saved : Option (Lease B))
    (h : Client.apply asRef cl inst EInst c entropy (.Boot saved) = ok (.Consumed, c₁)) :
    c.phase = .Stopped ∧ Client.boot asRef cl inst EInst c entropy saved = ok c₁ := by
  cases (DhcpEffect.apply_effect asRef cl inst EInst c entropy _ _).mp h with
  | boot hp hc => exact ⟨hp, hc⟩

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
  cases (DhcpEffect.apply_effect asRef cl inst EInst c entropy _ _).mp h with
  | network_none hl hc =>
    rw [DhcpClientTimers.with_lease_self' c none hl] at hc
    exact Or.inl ⟨hl, hc⟩
  | network_some hl hn hb => exact Or.inr ⟨_, _, hl, ⟨hn, hb⟩⟩

/-- `Client.apply` with `Inform` answered `Consumed`: a stopped client
starts an INFORM exchange for a host address. -/
theorem apply_inform_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (addr : U32)
    (h : Client.apply asRef cl inst EInst c entropy (.Inform addr) = ok (.Consumed, c₁)) :
    c.phase = .Stopped ∧ Dhcp.hostAddress (ofU32 addr) = true ∧
      Client.start_inform asRef cl inst EInst c entropy addr = ok c₁ := by
  cases (DhcpEffect.apply_effect asRef cl inst EInst c entropy _ _).mp h with
  | inform hp hb hc =>
    rw [DhcpEngineValues.host_address_spec] at hb
    exact ⟨hp, DhcpEffect.ok_inj hb, hc⟩

/-- `Client.apply` with `RenewEarly` answered `Consumed`: a BOUND client
with a lease begins renewing. -/
theorem apply_renew_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.apply asRef cl inst EInst c entropy .RenewEarly = ok (.Consumed, c₁)) :
    c.phase = .Bound ∧ c.lease.isSome = true ∧
      Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁ := by
  cases (DhcpEffect.apply_effect asRef cl inst EInst c entropy _ _).mp h with
  | renew hb hc =>
    have hr := ((DhcpEffect.renewable_effect asRef cl inst c true).mp hb).mp rfl
    exact ⟨hr.1, hr.2, hc⟩

/-- `Client.apply` with `Release` answered `Consumed`: a client with a lease
releases it. -/
theorem apply_release_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.apply asRef cl inst EInst c entropy .Release = ok (.Consumed, c₁)) :
    (∃ l, c.lease = some l) ∧ Client.release asRef cl inst EInst c entropy = ok c₁ := by
  cases (DhcpEffect.apply_effect asRef cl inst EInst c entropy _ _).mp h with
  | release hl hc => exact ⟨⟨_, hl⟩, hc⟩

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

import DhcpEngine.Effect.Client.Base
import DhcpEngine.Lemmas.Server.Lib

/-! # `config::settings_sound`, the one place proofs read it

`settings_sound config`: the default and the maximum lease are sound
(`lease_sound`) and in order (`dur_le`), the offer hold and the decline
probation are at most `LIMIT`, the client identifiers kept are at most 255
octets, and the keepalive interval is at least two hours.

Form: a check answering a `Bool`. `settings_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `settings_sound` checks. -/
structure SettingsRun (c : server.config.Config) : Prop where
  defaultLease : server.config.lease_sound c.default_lease = ok true
  maximumLease : server.config.lease_sound c.maximum_lease = ok true
  leaseOrder : dur_le c.default_lease c.maximum_lease = ok true
  offerHold : c.offer_hold_ms.val ≤ 2 ^ 62
  clientIdMax : c.client_id_bytes_max.val ≤ 255
  keepalive : 7200 ≤ c.host.keepalive_interval_seconds.val
  probation : ∀ p, c.decline_probation_s = some p → p.val ≤ 2 ^ 62

/-- The effect lemma of `config::settings_sound`. -/
theorem settings_sound_true (c : server.config.Config) :
    server.config.settings_sound c = ok true ↔ SettingsRun c := by
  unfold server.config.settings_sound
  simp only [guard_true, DhcpEngineClient.limit_eq, bind_ok]
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  have hoff : c.offer_hold_ms > 4611686018427387904#u64 ↔ 2 ^ 62 < c.offer_hold_ms.val := by
    rw [gt_iff_lt, UScalar.lt_equiv, hl]
  have hid : c.client_id_bytes_max > 255#usize ↔ 255 < c.client_id_bytes_max.val := Iff.rfl
  have hka : c.host.keepalive_interval_seconds < 7200#u32 ↔
      c.host.keepalive_interval_seconds.val < 7200 := Iff.rfl
  rcases hd : c.decline_probation_s with _ | s
  · simp only [ite_false_true, hoff, hid, hka, not_lt, and_true]
    constructor
    · intro h
      obtain ⟨d, h⟩ := h
      obtain ⟨m, h⟩ := h
      obtain ⟨o, h⟩ := h
      obtain ⟨oh, h⟩ := h
      obtain ⟨ci, ka⟩ := h
      exact { defaultLease := d, maximumLease := m, leaseOrder := o, offerHold := oh,
              clientIdMax := ci, keepalive := ka, probation := fun p hp => by rw [hd] at hp; cases hp }
    · intro r
      exact And.intro r.defaultLease (And.intro r.maximumLease (And.intro r.leaseOrder
        (And.intro r.offerHold (And.intro r.clientIdMax r.keepalive))))
  · have hs : s ≤ 4611686018427387904#u64 ↔ s.val ≤ 2 ^ 62 := by
      rw [UScalar.le_equiv, hl]
    simp only [ite_false_true, hoff, hid, hka, not_lt, ok.injEq, decide_eq_true_eq, hs]
    constructor
    · intro h
      obtain ⟨d, h⟩ := h
      obtain ⟨m, h⟩ := h
      obtain ⟨o, h⟩ := h
      obtain ⟨oh, h⟩ := h
      obtain ⟨ci, h⟩ := h
      obtain ⟨ka, pr⟩ := h
      exact { defaultLease := d, maximumLease := m, leaseOrder := o, offerHold := oh,
              clientIdMax := ci, keepalive := ka,
              probation := fun p hp => by rw [hd] at hp; cases hp; exact pr }
    · intro r
      exact And.intro r.defaultLease (And.intro r.maximumLease (And.intro r.leaseOrder
        (And.intro r.offerHold (And.intro r.clientIdMax (And.intro r.keepalive
          (r.probation s hd))))))

end DhcpServerEffect

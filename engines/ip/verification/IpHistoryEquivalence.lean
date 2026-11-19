import IpEngineSpec

/-!
# IP reassembly slots and histories before the shared keyed rows

`Machine.put` now erases the slot under its key with core's
`Admission.eraseKey`; storing a reassembly is `Admission.replaceKey`
(`Machine.put_some_replaceKey`). `Machine.tick` and `Machine.expire` release
the Identification history (`recent`) and the sent-packet history (`sent`)
with core's `Admission.keepLive` (`admission-spec`, `Admission/Keyed.lean`).
The definitions they had before are kept here, unchanged, under
`IpSpec.Before`, with a proof that each equals its replacement on every
input. Nothing else imports this file. The engine also states each old body
as `Machine.put_eq`, `Machine.tick_eq` and `Machine.expire_eq`, which its
proofs use.

What stays IP's own:
* The horizons. An Identification is kept for its maximum datagram lifetime
  (RFC 6864 section 4.3), a sent packet until `SentPacket.expires`; these
  are not the link's cooldown horizons.
* The ICMP error rate limit. `errorCredit` and `errorSendCredit` are token
  buckets refilled with time and spent per error (RFC 4443 section 2.4(f)),
  not a last-send time per key, so they do not use `Admission.Cooldown`.
* `Machine.putPath` replaces rows matching a route (`PathMtu.on`, which
  compares a normalized TOS), not rows with an equal key, so it stays a
  filter of its own.
* Reassembly slot expiry is by `due`, which reads the configuration per key,
  and reports Time Exceeded; it stays as it was.
-/

namespace IpSpec.Before

open IpSpec

/-- `Machine.put` as it was. -/
def Machine.put (s : IpSpec.Machine) (k : Key) (v : Option Reassembly) : IpSpec.Machine :=
  { s with slots := s.slots.filter (fun e => e.1 != k) ++
      (match v with | some r => [(k, r)] | none => []) }

/-- `Machine.tick` as it was. -/
def Machine.tick (cfg : Config) (s : IpSpec.Machine) (now : Nat) : IpSpec.Machine :=
  { s with now := now,
           recent := s.recent.filter (fun e => decide (now < e.2)),
           sent := s.sent.filter (fun p => decide (now < p.expires)),
           received := s.received ++ (s.pathMtu.filter (pmtuAgeDue cfg s now)).map (fun e =>
             .pathMtuProbeDue e.ipv6 e.source e.destination e.tos e.mtu),
           slots := s.slots.filter (fun e => !due cfg now e),
           errors := s.errors ++ (s.slots.filter (due cfg now)).filterMap expiryReport,
           errorCredit := min (cfg.errorBurst * 1000)
             (s.errorCredit + (now - s.now) * cfg.errorRate),
           errorSendCredit := min (cfg.errorBurst * 1000)
             (s.errorSendCredit + (now - s.now) * cfg.errorRate) }

/-- `Machine.expire` as it was. -/
def Machine.expire (cfg : Config) (s : IpSpec.Machine) (now : Nat) : IpSpec.Machine :=
  { s with now := now,
           recent := s.recent.filter (fun e => decide (now < e.2)),
           sent := s.sent.filter (fun p => decide (now < p.expires)),
           slots := s.slots.filter (fun e => !due cfg now e),
           errorCredit := min (cfg.errorBurst * 1000)
             (s.errorCredit + (now - s.now) * cfg.errorRate),
           errorSendCredit := min (cfg.errorBurst * 1000)
             (s.errorSendCredit + (now - s.now) * cfg.errorRate) }

end IpSpec.Before

namespace IpSpec.HistoryEquivalence

open IpSpec

theorem put_eq (s : Machine) (k : Key) (v : Option Reassembly) :
    Before.Machine.put s k v = s.put k v := rfl

theorem tick_eq (cfg : Config) (s : Machine) (now : Nat) :
    Before.Machine.tick cfg s now = s.tick cfg now := rfl

theorem expire_eq (cfg : Config) (s : Machine) (now : Nat) :
    Before.Machine.expire cfg s now = s.expire cfg now := rfl

/-- Bridge: slots keep one reassembly per key, and storing one adds at most
one slot (RFC 791 section 3.2: one buffer per buffer identifier). -/
theorem put_slots (s : Machine) (k : Key) (r : Reassembly)
    (distinct : (s.slots.map Prod.fst).Nodup) :
    ((s.put k (some r)).slots.map Prod.fst).Nodup ∧
      (s.put k (some r)).slots.length ≤ s.slots.length + 1 := by
  rw [Machine.put_some_replaceKey]
  exact ⟨Admission.nodup_keys_replaceKey (k, r) distinct,
    Admission.length_replaceKey_le Prod.fst (k, r) s.slots⟩

/-- Bridge: an Identification is released exactly when its lifetime ends,
and releasing never adds a row (RFC 6864 section 4.3). -/
theorem tick_recent (cfg : Config) (s : Machine) (now : Nat) (e : Key × Nat) :
    (e ∈ (s.tick cfg now).recent ↔ e ∈ s.recent ∧ now < e.2) ∧
      (s.tick cfg now).recent.length ≤ s.recent.length :=
  ⟨Admission.mem_keepLive, Admission.length_keepLive_le Prod.snd now s.recent⟩

end IpSpec.HistoryEquivalence

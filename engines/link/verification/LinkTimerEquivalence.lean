import LinkEngineSpec

/-!
# Link cooldowns, neighbor rows and packet queues before the shared ones

The link's ARP flood limit (RFC 1122 section 2.3.2.1), its Neighbor
Solicitation limit (RFC 4861 sections 7.2.2 and 7.3.3) and its unsolicited
NA spacing (RFC 4861 section 7.2.6) now use core's keyed cooldown
(`admission-spec`, `Admission/Cooldown.lean`): `nsAllowed` and `arpAllowed`
are `Admission.Cooldown.allowed`, `markNs` and `markArp` are
`Admission.Cooldown.mark`, `serviceAnnouncement` uses both for `lastNa`, and
`expireHistory` is `Admission.Cooldown.expire` on each history.
`putNeighbor` is `Admission.replaceKey` and `enqueue` is
`Admission.keepRecent` (`Admission/Keyed.lean`). The definitions they had
before are kept here, unchanged, under `LinkEngineSpec.Before`, with a proof
that each equals its replacement on every input. Nothing else imports this
file. The engine also states each old body as `X_eq`, which its proofs use.

What stays the link's own: each interval (RetransTimer, the configured ARP
interval, 1000 times RetransTimer for NAs) and each expiry horizon. The NS
and NA horizons are the largest wire RetransTimer a later Router
Advertisement could set, not today's timer (RFC 4861 sections 4.2 and
7.3.3), so pruning never permits a send a later timer forbids
(`ns_cooldown_preserved`, now the shared `allowed_expire_of_blocked`). This
is per-key spacing, not a token bucket: IP's ICMP `errorCredit` (RFC 4443
section 2.4(f)) stays IP's own. `enqueue` drops the oldest packet, which RFC
4861 section 7.2.2 permits for packets awaiting resolution; it is not core's
refusing `Queue::push`.
-/

namespace LinkEngineSpec.Before

open LinkEngineSpec
open Link.Nd (allNodes multicastMac)

/-- `putNeighbor` as it was. -/
def putNeighbor (s : State) (n : Neighbor) : State :=
  { s with neighbors := s.neighbors.filter (fun x => x.address != n.address) ++ [n] }

/-- `enqueue` as it was. -/
def enqueue (capacity : Nat) (q : List Packet6) (p : Packet6) : List Packet6 :=
  let next := q ++ [p]
  next.drop (next.length - capacity)

/-- `nsAllowed` as it was. -/
def nsAllowed (s : State) (a : Ip6) : Bool :=
  match s.lastNs.find? (fun x => x.1 == a) with
  | none => true
  | some (_, time) => time + s.retransTimer ≤ s.now

/-- `markNs` as it was. -/
def markNs (s : State) (a : Ip6) : State :=
  { s with lastNs := s.lastNs.filter (fun x => x.1 != a) ++ [(a, s.now)] }

/-- `arpAllowed` as it was. -/
def arpAllowed (s : State) (a : Bytes) : Bool :=
  match s.lastArp.find? (fun x => x.1 == a) with
  | none => true
  | some (_, time) => time + s.config.arpRequestInterval ≤ s.now

/-- `markArp` as it was. -/
def markArp (s : State) (a : Bytes) : State :=
  { s with lastArp := s.lastArp.filter (fun x => x.1 != a) ++ [(a, s.now)] }

/-- `serviceAnnouncement` as it was. -/
def serviceAnnouncement (s : State) (target : Ip6) : State :=
  match s.announcements.find? (fun a => a.target == target) with
  | none => s
  | some a =>
    let ready := match s.lastNa.find? (fun old => old.1 == target) with
      | none => true
      | some (_, last) => last + 1000 * s.retransTimer ≤ s.now
    if a.due > s.now || a.sent ≥ a.limit || !assigned s target || !ready then s else
    let p : Packet6 := {
      source := target, destination := allNodes,
      content := .nd { body := .na false false a.override target,
                       options := [.targetLinkAddr s.config.mac.toList] } }
    let a' := { a with sent := a.sent + 1, due := s.now + 1000 * s.retransTimer }
    emit { s with
      announcements := s.announcements.map (fun x => if x.target == target then a' else x),
      lastNa := s.lastNa.filter (fun old => old.1 != target) ++ [(target, s.now)] }
      (.ipv6 (multicastMac allNodes) p)

/-- `expireHistory` as it was. -/
def expireHistory (s : State) : State :=
  let horizon := max 4294967295 s.retransTimer
  { s with
    lastArp := s.lastArp.filter (fun entry => s.now < entry.2 + s.config.arpRequestInterval)
    lastNs := s.lastNs.filter (fun entry => s.now < entry.2 + horizon)
    lastNa := s.lastNa.filter (fun entry => s.now < entry.2 + 1000 * horizon) }

end LinkEngineSpec.Before

namespace LinkEngineSpec.TimerEquivalence

open LinkEngineSpec

theorem putNeighbor_eq (s : State) (n : Neighbor) : Before.putNeighbor s n = putNeighbor s n :=
  (LinkEngineSpec.putNeighbor_eq s n).symm

theorem enqueue_eq (capacity : Nat) (q : List Packet6) (p : Packet6) :
    Before.enqueue capacity q p = enqueue capacity q p := rfl

theorem nsAllowed_eq (s : State) (a : Ip6) : Before.nsAllowed s a = nsAllowed s a :=
  (LinkEngineSpec.nsAllowed_eq s a).symm

theorem markNs_eq (s : State) (a : Ip6) : Before.markNs s a = markNs s a := rfl

theorem arpAllowed_eq (s : State) (a : Bytes) : Before.arpAllowed s a = arpAllowed s a :=
  (LinkEngineSpec.arpAllowed_eq s a).symm

theorem markArp_eq (s : State) (a : Bytes) : Before.markArp s a = markArp s a := rfl

theorem serviceAnnouncement_eq (s : State) (target : Ip6) :
    Before.serviceAnnouncement s target = serviceAnnouncement s target :=
  (LinkEngineSpec.serviceAnnouncement_eq s target).symm

theorem expireHistory_eq (s : State) : Before.expireHistory s = expireHistory s := rfl

/-- Bridge: a neighbor update keeps one row per address and adds at most one
row (RFC 4861 section 5.1). -/
theorem putNeighbor_rows (s : State) (n : Neighbor)
    (distinct : (s.neighbors.map Neighbor.address).Nodup) :
    ((putNeighbor s n).neighbors.map Neighbor.address).Nodup ∧
      (putNeighbor s n).neighbors.length ≤ s.neighbors.length + 1 :=
  ⟨Admission.nodup_keys_replaceKey n distinct,
    Admission.length_replaceKey_le Neighbor.address n s.neighbors⟩

/-- Bridge: a per-neighbor queue never exceeds its capacity, and with room
for one packet the newest is kept (RFC 4861 section 7.2.2). -/
theorem enqueue_bounded (capacity : Nat) (q : List Packet6) (p : Packet6) :
    (enqueue capacity q p).length ≤ capacity ∧ (0 < capacity → p ∈ enqueue capacity q p) :=
  ⟨Admission.length_keepRecent_le capacity _, fun positive =>
    Admission.mem_keepRecent_append positive q p⟩

/-- Bridge: after an NS to `a`, the next NS to `a` waits RetransTimer, and
no other neighbor's limit changes (RFC 4861 section 7.2.2). -/
theorem markNs_spacing (s : State) (a b : Ip6) (later : Nat) :
    Admission.Cooldown.allowed (markNs s a).lastNs s.retransTimer later a =
        decide (s.now + s.retransTimer ≤ later) ∧
      (a ≠ b → Admission.Cooldown.allowed (markNs s a).lastNs s.retransTimer later b =
        Admission.Cooldown.allowed s.lastNs s.retransTimer later b) :=
  ⟨Admission.Cooldown.allowed_mark_self _ a _ _ _, fun other =>
    Admission.Cooldown.allowed_mark_of_ne _ _ _ _ other⟩

end LinkEngineSpec.TimerEquivalence

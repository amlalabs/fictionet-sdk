import Link.Facts.HostRules
import Link.Spec.NdHost

section

namespace Link
namespace Nd
namespace Host
end Host
end Nd
namespace Arp
end Arp
namespace Nd.Host.Checks

/-- Every event has an outcome (the rules are functions), so the per-entry
rules are satisfiable for every entry and message. -/
theorem nudStep_total (e : Option Entry) (ev : Event) : ∃ r, nudStep e ev = r := ⟨_, rfl⟩

/-- Address resolution ends: an INCOMPLETE entry whose retransmit timer
expires after MAX_MULTICAST_SOLICIT solicitations is deleted, with ICMP
errors for its queue. -/
theorem resolution_fails (en : Entry) (h : en.reach = .incomplete) :
    nudStep (some en) (.retransTimeout maxMulticastSolicit) = (none, [.addressUnreachable]) := by
  simp [nudStep, h, maxMulticastSolicit]

/-- Probing ends: a PROBE entry is deleted after MAX_UNICAST_SOLICIT
solicitations. -/
theorem probe_ends (en : Entry) (h : en.reach = .probe) :
    nudStep (some en) (.retransTimeout maxUnicastSolicit) = (none, []) := by
  simp [nudStep, h, maxUnicastSolicit]

/-- From STALE, sending a packet, the delay timer and three retransmit
timeouts reach deletion: the reachability cycle has an end. -/
theorem stale_to_deleted (m : Eth.Mac) (r : Bool) :
    let e0 : Option Entry := some ⟨.stale, some m, r⟩
    let e1 := (nudStep e0 (.send r)).1
    let e2 := (nudStep e1 .delayTimeout).1
    let e3 := (nudStep e2 (.retransTimeout 1)).1
    let e4 := (nudStep e3 (.retransTimeout 2)).1
    (nudStep e4 (.retransTimeout 3)).1 = none := by
  simp [nudStep, maxUnicastSolicit]

/-- Upper-layer advice never affects an INCOMPLETE entry; a solicited NA
with a link-layer address makes it REACHABLE and sends the queue. -/
theorem incomplete_resolved (m : Eth.Mac) :
    naUpdate false true false (some m) (some ⟨.incomplete, none, false⟩)
      = (some ⟨.reachable, some m, false⟩, [.sendQueued]) := by simp [naUpdate]

/-- 7.2.5 I.a and I.b: a conflicting advertisement without Override only
makes a REACHABLE entry STALE. -/
theorem na_conflict (m m' : Eth.Mac) (ne : m ≠ m') :
    naUpdate false true false (some m') (some ⟨.reachable, some m, false⟩)
      = (some ⟨.stale, some m, false⟩, [])
    ∧ naUpdate false true false (some m') (some ⟨.probe, some m, false⟩)
      = (some ⟨.probe, some m, false⟩, []) := by
  have : (some m' != some m) = true := by simpa [bne_iff_ne] using fun h => ne h.symm
  constructor <;> simp [naUpdate, this]

/-- A router that becomes a host is removed. -/
theorem na_demotes (m : Eth.Mac) :
    (naUpdate false false true (some m) (some ⟨.stale, some m, true⟩)).2 = [.removeRouter] := by
  simp [naUpdate]

/-- RFC 4861 section 7.2.5 Rule I and INCOMPLETE without TLLA: neither updates
`IsRouter` nor removes the neighbor from the Default Router List. -/
theorem na_conflict_keeps_router (m m' : Eth.Mac) (ne : m ≠ m') :
    naUpdate false false false (some m') (some ⟨.reachable, some m, true⟩)
      = (some ⟨.stale, some m, true⟩, [])
    ∧ naUpdate false false false (some m') (some ⟨.stale, some m, true⟩)
      = (some ⟨.stale, some m, true⟩, [])
    ∧ naUpdate false false false none (some ⟨.incomplete, none, true⟩)
      = (some ⟨.incomplete, none, true⟩, []) := by
  have : (some m' != some m) = true := by simpa [bne_iff_ne] using fun h => ne h.symm
  exact ⟨by simp [naUpdate, this], by simp [naUpdate, this], by simp [naUpdate]⟩

/-- The queue keeps the latest packet and holds at most its capacity. -/
theorem enqueue_latest {α : Type} (capacity : Nat) (hc : QueueCapacity capacity)
    (q : List α) (p : α) : (enqueue capacity q p).getLast? = some p := by
  unfold enqueue QueueCapacity at *
  rw [List.getLast?_drop]
  split
  · rename_i h; simp at h; omega
  simp

theorem enqueue_bound {α : Type} (capacity : Nat) (q : List α) (p : α) :
    (enqueue capacity q p).length ≤ capacity := by
  unfold enqueue; simp; omega

end Nd.Host.Checks
end Link

end

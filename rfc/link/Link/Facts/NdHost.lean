import Link.Facts.HostRules
import Link.Spec.NdHost

section

namespace Link
namespace Nd
namespace Host
/-- A nonce encoded in six octets reads back at its original value. -/
theorem nonceSixOf_raw {n : Nat} (bound : n < 2 ^ 48) :
    nonceSixOf (nonceRawOption n).body = if n = 0 then none else some n := by
  unfold nonceSixOf nonceRawOption
  simp only [List.length_cons, List.length_nil, ↓reduceIte, byteAt, List.getD_cons_zero,
    List.getD_cons_succ, UInt8.toNat_ofNat']
  have d₀ := Nat.div_add_mod n 256
  have d₁ := Nat.div_add_mod (n / 2 ^ 8) 256
  have d₂ := Nat.div_add_mod (n / 2 ^ 16) 256
  have d₃ := Nat.div_add_mod (n / 2 ^ 24) 256
  have d₄ := Nat.div_add_mod (n / 2 ^ 32) 256
  have high : n / 2 ^ 40 < 256 := by omega
  simp only [Nat.div_div_eq_div_mul] at d₁ d₂ d₃ d₄
  have digits :
      n / 2 ^ 40 * 2 ^ 40 + n / 2 ^ 32 % 256 * 2 ^ 32 +
        n / 2 ^ 24 % 256 * 2 ^ 24 + n / 2 ^ 16 % 256 * 2 ^ 16 +
        n / 256 % 256 * 256 + n % 256 = n := by
    norm_num at d₀ d₁ d₂ d₃ d₄ ⊢
    omega
  simp only [show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_mod, Nat.mod_eq_of_lt high]
  rw [digits]

theorem dadOnNs_sent_eq (lb : Bool) (src : Ip6) (d : Dad) :
    (dadOnNs lb src d).1.sent = d.sent := by
  unfold dadOnNs
  split
  · rfl
  · dsimp only; split <;> (split <;> rfl)

theorem nonceRawOption_inj {n₁ n₂ : Nat} (bound₁ : n₁ < 2 ^ 48) (bound₂ : n₂ < 2 ^ 48)
    (equal : nonceRawOption n₁ = nonceRawOption n₂) : n₁ = n₂ := by
  have read := congrArg (fun o => nonceSixOf o.body) equal
  rw [nonceSixOf_raw bound₁, nonceSixOf_raw bound₂] at read
  by_cases left : n₁ = 0 <;> by_cases right : n₂ = 0 <;> simp_all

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

section

namespace Link.Nd.Host

/-- Selection in turn selects a router on the list. -/
theorem nextInTurn_mem {places : List (Option Ip6)} {next : Nat} {r : Ip6}
    (h : nextInTurn places next = some r) : some r ∈ places := by
  unfold nextInTurn at h
  obtain ⟨a, mem, ha⟩ := List.exists_of_findSome?_eq_some h
  simp only [id] at ha
  subst ha
  rcases List.mem_append.mp mem with h | h
  · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_take h

/-- Selection in turn selects a router whenever the list holds one. -/
theorem nextInTurn_isSome {places : List (Option Ip6)} (listed : ∃ r, some r ∈ places)
    (next : Nat) : (nextInTurn places next).isSome = true := by
  obtain ⟨r, mem⟩ := listed
  unfold nextInTurn
  cases h : (places.drop next ++ places.take next).findSome? id with
  | some _ => rfl
  | none =>
    have inTurn : some r ∈ places.drop next ++ places.take next := by
      rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]
      exact mem
    have none := List.findSome?_eq_none_iff.mp h (some r) inTurn
    simp at none

end Link.Nd.Host

end

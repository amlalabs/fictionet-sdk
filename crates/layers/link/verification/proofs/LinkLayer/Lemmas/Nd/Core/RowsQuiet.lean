import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # No timer of Neighbor Discovery is due

`RowsQuiet s`: at the link's time every row of the link's tables has its next deadline still to come. A test
of an address waits for its end or for its next try, a neighbor in DELAY, INCOMPLETE or PROBE waits, a
solicitation to send waits for its spacing, and every default router is alive.

It holds when the link's timer is after its time (`RowsQuiet.of_due`), and a step of the cache that leaves its
row STALE or in DELAY keeps it (`RowsQuiet.apply6`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s s' : lm.State} {q q' : _root_.Link.Calls.State}

structure RowsQuiet (s : lm.State) : Prop where
  tests : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    (o.dad.sent.val = 1 ∧ s.now.val < o.last.val + s.nd.retrans_ms.val) ∨
    (o.dad.sent.val = 0 ∧ s.now.val < ownRetryAt o s.nd.retrans_ms)
  neighbors : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
    (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
    ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
      s.now.val < n.since.val + s.nd.retrans_ms.val)
  solicitations : ¬ awaitsTest s.nd → ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    match n.ns_spaced_from with
    | .Never => False
    | .At t => s.now.val < t.val + s.nd.retrans_ms.val
  solicitations_tentative : awaitsTest s.nd → ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    s.now.val < max (unsendableBaseVal n + unsendableWaitVal s.nd.retrans_ms.val)
      (whenReady n.ns_spaced_from s.nd.retrans_ms.val)
  routers : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val

/-- The parts `RowsQuiet` reads. -/
def quietParts (s : lm.State) :=
  (s.now, s.nd.own, s.nd.own_len, s.nd.retrans_ms, s.nd.cache, s.nd.routers)

/-- A change to parts it does not read. -/
theorem RowsQuiet.unread (quiet : RowsQuiet s) (same : quietParts s' = quietParts s) : RowsQuiet s' := by
  simp only [quietParts, Prod.mk.injEq] at same
  obtain ⟨now, own, len, retrans, cache, routers⟩ := same
  constructor
  · rw [now, own, len, retrans]; exact quiet.tests
  · rw [now, cache, retrans]; exact quiet.neighbors
  · unfold awaitsTest; rw [now, cache, retrans, own, len]; exact quiet.solicitations
  · unfold awaitsTest; rw [now, cache, retrans, own, len]; exact quiet.solicitations_tentative
  · rw [now, routers]; exact quiet.routers

/-- The link's timer is after its time. -/
theorem RowsQuiet.of_due (inv : StateInv c s q) (later : s.now.val < s.due.val) : RowsQuiet s := by
  have clamp : ∀ n, activeAt n ≤ n := fun n => Nat.min_le_left _ _
  constructor
  · intro i hi o ho tentative
    have facts := inv.own_dad_inv i hi o ho tentative
    have bound := inv.due_bound.2.1 i hi o ho tentative
    have most := facts.sent_le
    by_cases unsent : o.dad.sent.val = 0
    · have := (facts.unsent unsent).2
      have := clamp (max (q.nd.started (ip6Of o.address)) (ownRetryAt o s.nd.retrans_ms))
      have := facts.started_le
      exact .inr ⟨unsent, by omega⟩
    · have once : o.dad.sent.val = 1 := by omega
      have := (facts.sent_once once).2.2
      have := clamp (o.last.val + s.nd.retrans_ms.val)
      exact .inl ⟨once, by omega⟩
  · intro n member used live
    have bound := (inv.due_bound.2.2.1 n member used).1
    have deadline := (inv.cache_fields n member used).deadline_eq live
    refine ⟨fun delay => ?_, fun waits none_ => ?_⟩
    · simp only [cacheDeadline, delay] at deadline
      have := clamp (n.since.val + 5000)
      omega
    · have := clamp (n.since.val + s.nd.retrans_ms.val)
      rcases waits with reach | reach <;> simp only [cacheDeadline, reach, none_] at deadline <;> omega
  · intro sends n member used wants
    have bound := (inv.due_bound.2.2.1 n member used).2 wants
    rw [nsDueAt_sends sends] at bound
    have := clamp (whenReady n.ns_spaced_from s.nd.retrans_ms.val)
    cases spaced : n.ns_spaced_from with
    | Never => simp only [spaced, whenReady] at *; omega
    | At t => simp only [spaced, whenReady] at *; omega
  · intro waits n member used wants
    have bound := (inv.due_bound.2.2.1 n member used).2 wants
    rw [nsDueAt_awaits waits] at bound
    have := clamp (unsendableTentativeAt s.nd.retrans_ms.val n)
    unfold unsendableTentativeAt at bound this
    omega
  · intro r member used
    have bound := inv.due_bound.2.2.2 r member used
    have := (inv.routers_fields r member used).2
    have := clamp (r.since.val + r.lifetime_ms.val)
    omega

/-- A step of the cache that leaves its row STALE or in DELAY. The row is one the cache had in that state, or
its time starts now. -/
theorem RowsQuiet.apply6 {address : U128} {en : nd.Entry} {actions : nd.Actions} (quiet : RowsQuiet s)
    (inv : StateInv c s q) (inv' : StateInv c s' q') (post : Apply6Post s address (some en) actions s')
    (same : (s'.now, s'.nd.own, s'.nd.own_len, s'.nd.retrans_ms) =
      (s.now, s.nd.own, s.nd.own_len, s.nd.retrans_ms))
    (waits : en.reach = .Stale ∨ en.reach = .Delay) : RowsQuiet s' := by
  simp only [Prod.mk.injEq] at same
  obtain ⟨now, own, len, retrans⟩ := same
  have target : ∀ n ∈ s'.nd.cache.val, n.address = address → n.entry.reach = .Stale ∨ n.entry.reach = .Delay := by
    intro n member at_
    obtain ⟨_, is, entry, -⟩ := post.target_cache_entry n member at_ (post.target_cache_live en rfl n member at_)
    cases is
    rw [entry]
    exact waits
  constructor
  · rw [now, own, len, retrans]; exact quiet.tests
  · intro n member used live
    rw [now, retrans]
    by_cases at_ : n.address = address
    · refine ⟨fun delay => ?_, fun other => ?_⟩
      · obtain ⟨_, is, entry, ⟨old, held, oldAt, oldReach, since, -⟩ | since, -⟩ :=
          post.target_cache_entry n member at_ live
        · cases is
          have was : old.entry.reach = .Delay := by rw [oldReach, ← entry]; exact delay
          have oldUsed : old.address ≠ 0#u128 := by rw [oldAt, ← at_]; exact used
          rw [since]
          exact (quiet.neighbors old held oldUsed
            (live_of_not_incomplete inv held oldUsed (fun h => by rw [was] at h; cases h))).1 was
        · rw [since]; omega
      · rcases target n member at_ with reach | reach <;> rw [reach] at other <;> rcases other with h | h <;> cases h
    · exact quiet.neighbors n (post.other_cache_mem n member used at_) used live
  · intro sends n member used wants
    unfold awaitsTest at sends
    rw [own, len] at sends
    rw [now, retrans]
    by_cases at_ : n.address = address
    · have sends := ((inv'.cache_fields n member used).want_ns_sent wants).2
      rcases target n member at_ with reach | reach <;> rw [reach] at sends <;> rcases sends with h | h <;> cases h
    · exact quiet.solicitations sends n (post.other_cache_mem n member used at_) used wants
  · intro waits n member used wants
    unfold awaitsTest at waits
    rw [own, len] at waits
    rw [now, retrans]
    by_cases at_ : n.address = address
    · have sends := ((inv'.cache_fields n member used).want_ns_sent wants).2
      rcases target n member at_ with reach | reach <;> rw [reach] at sends <;> rcases sends with h | h <;> cases h
    · exact quiet.solicitations_tentative waits n (post.other_cache_mem n member used at_) used wants
  · intro r member used
    obtain ⟨old, held, oldUsed, same⟩ := post.routers_preserved r member used
    rw [now, ← same]
    exact quiet.routers old held oldUsed

end LinkLayerNdCore

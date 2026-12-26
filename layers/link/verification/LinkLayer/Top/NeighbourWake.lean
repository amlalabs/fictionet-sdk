import LinkLayer.Inv.State.Awaits
import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.Form.Ethernet.Clock

/-! # Link wakes for neighbour timers

A retransmission or a cooldown in the state reached by the Link log bounds the public wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop
open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {clock : U64} {log : List LinkConfigEv}
  {crossed : LinkCrossed} {cs : LinkConfigState} {config : memory.Config}

private theorem wake_by_timer (called : LinkCalled config False s) {t : Nat}
    (timer : s.due.val < U64.max ∧ s.due.val ≤ t) :
    ∃ w, linkLayer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  have free : LinkEffect.deferredAt s.deferred s.now = false := by
    rw [called.never_deferred]
    rfl
  refine ⟨LinkEffect.plainWake s, LinkEffect.wake_plain Mem s free, ?_⟩
  have early : (LinkEffect.plainWake s).val ≤ s.due.val := by
    unfold LinkEffect.plainWake
    split
    · exact Nat.zero_le _
    · split
      · scalar_tac
      · exact le_rfl
  omega

/-- An incomplete neighbour's retransmission bounds the wake when an address is assigned. -/
theorem LinkClockRelBody.wake_by_retransmission (rel : LinkClockRelBody c₀ s clock log crossed cs)
    (called : LinkCalled config False s) (assigned : ∃ a, cs.state.nd.assigned a = true)
    {hop : Ip6} {entry : Entry} (cached : cs.state.nd.cache hop = some entry)
    (incomplete : entry.reach = .incomplete) {t : Nat}
    (due : cs.state.nd.since hop + cs.state.nd.vars.retransTimer ≤ t) :
    ∃ w, linkLayer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  have inv := rel.at_target.inv
  rw [inv.cache_eq] at cached
  obtain ⟨row, found, read⟩ := Option.bind_eq_some_iff.mp cached
  have member := List.mem_of_find?_eq_some found
  have named := List.find?_some found
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at named
  obtain ⟨nonzero, address⟩ := named
  have live : row.failed = false := by
    cases failed : row.failed <;> simp_all
  have reach : row.entry.reach = .Incomplete := by
    have same : readEntry row.entry = entry := by simpa [live] using read
    rw [← same] at incomplete
    cases kind : row.entry.reach <;> simp [readEntry, readReach, kind] at incomplete ⊢
  have fields := inv.cache_fields row member nonzero
  have bounds := inv.due_bound.2.2.1 row member nonzero
  have since : row.since.val ≤ cs.state.nd.since hop := address ▸ (fields.since_owed live).1
  have retrans : cs.state.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  have early : s.due.val ≤ activeAt (row.since.val + s.nd.retrans_ms.val) := by
    by_cases pending : row.want_ns = .Nothing
    · have deadline : row.deadline.val = activeAt (row.since.val + s.nd.retrans_ms.val) := by
        simpa only [cacheDeadline, reach, pending] using fields.deadline_eq live
      exact deadline ▸ bounds.1
    · have sends : ¬ awaitsTest s.nd :=
        fun waiting => (inv.awaitsTest_iff.mp waiting).1 assigned
      have bound := bounds.2 pending
      rw [nsDueAt_sends sends] at bound
      refine bound.trans (activeAt_mono ?_)
      cases stamp : row.ns_spaced_from with
      | Never => exact Nat.zero_le _
      | At last =>
        exact (Nat.min_le_right _ _).trans
          (Nat.add_le_add_right (inv.cache_spaced_le_since row member nonzero last stamp) _)
  have bound : s.due.val ≤ activeAt (cs.state.nd.since hop + cs.state.nd.vars.retransTimer) :=
    early.trans (activeAt_mono (by rw [retrans]; exact Nat.add_le_add_right since _))
  have limit : activeAt (cs.state.nd.since hop + cs.state.nd.vars.retransTimer) < U64.max := by
    unfold activeAt
    have big : 0 < U64.max := by simp [U64.max, U64.numBits]
    omega
  exact wake_by_timer called ⟨bound.trans_lt limit, bound.trans ((Nat.min_le_left _ _).trans due)⟩

/-- Link wakes by the end of a cooldown that was still in force at or after the log's clock. -/
theorem LinkClockRelBody.wake_by_cooldown (rel : LinkClockRelBody c₀ s clock log crossed cs)
    (called : LinkCalled config False s) {hop : U128} (nonzero : hop ≠ 0#u128)
    {from_ t : Nat} (clock_le : clock.val ≤ from_) (cooling : cs.state.nd.CoolingDown (ip6Of hop) from_)
    (ended : ¬ cs.state.nd.CoolingDown (ip6Of hop) t) :
    ∃ w, linkLayer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨expiry, recorded, live⟩ := cooling
  have inv := rel.at_target.inv
  obtain ⟨row, member, rfl, failed, deadline⟩ :=
    (inv.nd_cooldown hop nonzero expiry (clock_le.trans_lt live)).mp recorded
  have bound := (inv.due_bound.2.2.1 row member nonzero).1
  have finite := (inv.cache_failed row member nonzero failed).2.2
  have expired : expiry ≤ t := Nat.le_of_not_gt fun later => ended ⟨expiry, recorded, later⟩
  exact wake_by_timer called ⟨bound.trans_lt finite, bound.trans (deadline.trans_le expired)⟩

end LinkLayerForm

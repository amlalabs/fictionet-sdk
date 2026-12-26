import StackProofs.Acceptance.Sent

/-! # When a full neighbour cache stops blocking a request -/

open _root_.Link.Calls _root_.Link.Nd

set_option autoImplicit false

namespace StackAccept

theorem FailedBefore.earlier {n : NdState} {a : Ip6} {from_ t : Nat} (time : from_ ≤ t)
    (failed : FailedBefore n a t) : FailedBefore n a from_ := by
  obtain ⟨expiry, recorded, live, recent, unchanged⟩ := failed
  exact ⟨expiry, recorded, by omega, by omega, unchanged⟩

/-- In one record, a full cache stops holding a hop only at the end of that hop's cooldown
or at the retransmission time of an incomplete neighbour. -/
theorem Full6.release {n : NdState} {hop : List UInt8} {from_ t : Nat} (time : from_ ≤ t)
    (full : Full6 n from_ hop) (room : ¬ Full6 n t hop) :
    (∃ a, a.toList = hop ∧ n.CoolingDown a from_ ∧ ¬ n.CoolingDown a t) ∨
    ∃ b e, n.cache b = some e ∧ e.reach = .incomplete ∧ n.since b + n.vars.retransTimer ≤ t := by
  classical
  by_contra no
  obtain ⟨a, named, missing, unlisted, others, distinct, eight, held⟩ := full
  have cool (before : n.CoolingDown a from_) : n.CoolingDown a t := by
    by_contra after
    exact no (.inl ⟨a, named, before, after⟩)
  refine room ⟨a, named, missing, unlisted, others, distinct, eight, fun b member => ?_⟩
  obtain ⟨e, cached, router | ⟨lookup, sent, limit, _, failed⟩ | ⟨reachable, cooling, warm⟩⟩ := held b member
  · exact ⟨e, cached, .inl router⟩
  · have recent : t < n.since b + n.vars.retransTimer := by
      by_contra late
      exact no (.inr ⟨b, e, cached, lookup, Nat.le_of_not_gt late⟩)
    exact ⟨e, cached, .inr (.inl ⟨lookup, sent, limit, recent, fun before => cool (failed (before.earlier time))⟩)⟩
  · have stillWarm : ¬ n.CoolingDown b t := fun ⟨expiry, recorded, live⟩ =>
      warm ⟨expiry, recorded, time.trans_lt live⟩
    exact ⟨e, cached, .inr (.inr ⟨reachable, cool cooling, stillWarm⟩)⟩

end StackAccept

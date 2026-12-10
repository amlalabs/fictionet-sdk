import LinkLayer.Lemmas.WakeProgress.Burst

/-! # `linkBurst` is bounded by the fixed arrays

`linkBurst s ≤ 1389` on every link the invariant holds of:
`coreWakeRank ≤ 10 + 10 * 2 + 10 * 4 + 8 * 60 + 100 * 8 = 1350` (the
solicitation timer, 2 routers, 4 own addresses, 8 Neighbor Cache rows of
weight at most 60, 8 owed frames), `owed_len ≤ 8`, `dadUnsentCount ≤ 4`,
`rsBurst ≤ 3` and `arpBurst ≤ 8 * 3`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- The bound `linkBurst_le` gives. -/
def burstBound : Nat := 1389

theorem sum_map_le_mul {α : Type} (f : α → Nat) (k : Nat) (l : List α)
    (h : ∀ x, f x ≤ k) : (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x
    omega

theorem cacheSlotWeight_le (n : nd.Neighbour6) : cacheSlotWeight n ≤ 60 := by
  unfold cacheSlotWeight
  split
  · omega
  · split
    · omega
    · split <;> (try split) <;> omega

theorem arpSlotBurst_le (n : Neighbour) : arpSlotBurst n ≤ 3 := by
  unfold arpSlotBurst
  split <;> omega

theorem knownNdCount_le (s : ArrayLink) : knownNdCount s ≤ s.owed_len.val := by
  unfold knownNdCount
  refine (List.countP_le_length).trans ?_
  simp [ringElems]

/-- **`linkBurst` is bounded by the fixed arrays.** -/
theorem linkBurst_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : linkBurst s ≤ burstBound := by
  have own4 : s.nd.own.val.length = 4 := s.nd.own.property
  have rt2 : s.nd.routers.val.length = 2 := s.nd.routers.property
  have ca8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have nb8 : s.neighbours.val.length = 8 := s.neighbours.property
  have take4 : (s.nd.own.val.take s.nd.own_len.val).length ≤ 4 := by
    rw [List.length_take, own4]; omega
  have owed8 := inv.owed_len_le
  have hrt : (s.nd.routers.val.countP fun r => r.address != 0#u128) ≤ 2 :=
    List.countP_le_length.trans rt2.le
  have htent : ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) ≤ 4 :=
    List.countP_le_length.trans take4
  have hcache : (s.nd.cache.val.map cacheSlotWeight).sum ≤ 480 := by
    have := sum_map_le_mul cacheSlotWeight 60 s.nd.cache.val cacheSlotWeight_le
    rw [ca8] at this; omega
  have hknown := knownNdCount_le s
  have hcore : coreWakeRank s ≤ 1350 := by
    unfold coreWakeRank
    split <;> omega
  have hdad : dadUnsentCount s ≤ 4 := by
    unfold dadUnsentCount
    exact List.countP_le_length.trans take4
  have hrs : rsBurst s ≤ 3 := by
    unfold rsBurst
    split <;> omega
  have harp : arpBurst s ≤ 24 := by
    unfold arpBurst
    have := sum_map_le_mul arpSlotBurst 3 s.neighbours.val arpSlotBurst_le
    rw [nb8] at this; omega
  unfold linkBurst burstBound
  omega

#print axioms linkBurst_le

end LinkNoHangs

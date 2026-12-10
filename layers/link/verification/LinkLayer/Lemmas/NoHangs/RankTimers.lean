import LinkLayer.Lemmas.NoHangs.RankParts
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Effect.Prepare

/-! # The timers and the prune do not raise `nhRank`

`discovery::Link::timers` keeps or lowers the core (`linkBurst_timers_le`),
leaves the ARP table and deadline, and stores `next_due`, so the ND flag is
down after it (`timers_rank`). `prune_owed` runs the timers when due and
drops expired anycast advertisements, which lowers or keeps the core and
touches nothing else of the rank (`prune_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerNdCore

set_option autoImplicit false

namespace LinkNoHangs

/-- **The timers lower or keep the core and put the ND flag down.** -/
theorem timers_rank {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    coreWakeRank s' ≤ coreWakeRank s ∧ unresolvedCount s' = unresolvedCount s ∧
      arpFlag s' = arpFlag s ∧ dueFlag s' = 0 ∧ nhRank s' ≤ nhRank s := by
  have post := timers_rank_post inv hdue htm
  have core := (linkBurst_timers_le inv hdue htm).2.1
  have unres := unresolvedCount_congr post.neighbours
  have arp := arpFlag_congr post.arp_due post.addresses_len post.neighbours
  have due := dueFlag_zero post.due_eq
  exact ⟨core, unres, arp, due, nhRank_le core (le_of_eq unres) (le_of_eq arp) (by rw [due]; exact Nat.zero_le _)⟩

/-- **The prune lowers or keeps the rank**: the core, and the ND flag when
it runs the timers. -/
theorem prune_rank {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    coreWakeRank s' ≤ coreWakeRank s ∧ unresolvedCount s' = unresolvedCount s ∧
      arpFlag s' = arpFlag s ∧ dueFlag s' ≤ dueFlag s ∧
      (s.due.val ≤ s.now.val → dueFlag s' = 0) ∧ nhRank s' ≤ nhRank s := by
  rw [LinkEffect.prune_owed_eq] at hpr
  obtain ⟨s1, h1, hexp⟩ := Library.bind_ok_inv hpr
  obtain ⟨q1, inv1, hnow1, core1, unres1, arp1, due1, due1z⟩ : ∃ q1, StateInv c s1 q1 ∧ s1.now = s.now ∧
      coreWakeRank s1 ≤ coreWakeRank s ∧ unresolvedCount s1 = unresolvedCount s ∧
      arpFlag s1 = arpFlag s ∧ dueFlag s1 ≤ dueFlag s ∧ (s.due.val ≤ s.now.val → dueFlag s1 = 0) := by
    by_cases hge : s.now ≥ s.due
    · rw [ite_eq_left hge] at h1
      have hdue : s.due.val ≤ s.now.val := hge
      obtain ⟨s2, _, q2, tpost⟩ := timers_spec inv hdue
      rw [tpost.run, ok.injEq] at h1
      subst h1
      obtain ⟨core, unres, arp, due, -⟩ := timers_rank inv hdue tpost.run
      exact ⟨q2, tpost.inv, tpost.now_eq, core, unres, arp, by rw [due]; exact Nat.zero_le _,
        fun _ => due⟩
    · rw [ite_eq_right hge, ok.injEq] at h1
      subst h1
      exact ⟨q, inv, rfl, le_refl _, rfl, rfl, le_refl _, fun h => absurd h hge⟩
  rw [← hnow1] at hexp
  obtain ⟨heq, core2, -⟩ :=
    expire_anycast_owed_rank_post s1 inv1.owed_start_lt inv1.owed_len_le hexp
  have nd : s'.nd = s1.nd := by rw [heq]
  have nb : s'.neighbours = s1.neighbours := by rw [heq]
  have unres := unresolvedCount_congr nb
  have arp := arpFlag_congr (s := s1) (s' := s') (by rw [heq]) (by rw [heq]) nb
  have due := dueFlag_congr (s := s1) (s' := s') (by rw [heq]) nd
  refine ⟨Nat.le_trans core2 core1, unres.trans unres1, arp.trans arp1, by rw [due]; exact due1,
    fun h => by rw [due]; exact due1z h, ?_⟩
  exact nhRank_le (Nat.le_trans core2 core1) (le_of_eq (unres.trans unres1))
    (le_of_eq (arp.trans arp1)) (by rw [due]; exact due1)

end LinkNoHangs

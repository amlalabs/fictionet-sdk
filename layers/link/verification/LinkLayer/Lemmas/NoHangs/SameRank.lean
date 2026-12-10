import LinkLayer.Lemmas.NoHangs.RankTimers
import LinkLayer.Lemmas.WakeProgress.PruneOwed

/-! # The timers and the prune when they keep `nhRank`

Neither raises the rank (`timers_rank`, `prune_rank`). When one keeps it,
it keeps the progress proof's `wakeRank` too, which then keeps every field
of Neighbor Discovery that the next ND deadline and the core read
(`same_rank_fields`): so the next deadline (`pureNextDue`) and the ND
messages owed (`knownNdCount`) are as they were. Timers that keep the rank
found the ND deadline exact (`timers_same`, `prune_same`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerNdCore

set_option autoImplicit false

namespace LinkNoHangs

theorem pureNextDue_of_nd {s1 s2 : ArrayLink}
    (h1 : s1.nd.own = s2.nd.own) (h2 : s1.nd.own_len = s2.nd.own_len)
    (h3 : s1.nd.cache = s2.nd.cache) (h4 : s1.nd.routers = s2.nd.routers)
    (h6 : s1.nd.retrans_ms = s2.nd.retrans_ms)
    (h7 : s1.nd.solicit_at = s2.nd.solicit_at) :
    pureNextDue s1 = pureNextDue s2 := by
  unfold pureNextDue
  rw [h1, h2, h3, h4, h6, h7]

theorem knownNd_of_core {s1 s2 : ArrayLink} (core : coreWakeRank s1 = coreWakeRank s2)
    (h1 : s1.nd.own = s2.nd.own) (h2 : s1.nd.own_len = s2.nd.own_len)
    (h3 : s1.nd.cache = s2.nd.cache) (h4 : s1.nd.routers = s2.nd.routers)
    (h7 : s1.nd.solicit_at = s2.nd.solicit_at) :
    knownNdCount s1 = knownNdCount s2 := by
  unfold coreWakeRank at core
  rw [h1, h2, h3, h4, h7] at core
  omega

/-- `wakeRank` is the core, the ND flag and two terms a step that keeps the
clock, the ARP deadline, the addresses and the ARP rows keeps. -/
theorem wakeRank_eq_of_core {s s' : ArrayLink} (core : coreWakeRank s' = coreWakeRank s)
    (due : dueFlag s' = dueFlag s) (now : s'.now = s.now) (arp : s'.arp_due = s.arp_due)
    (addr : s'.addresses_len = s.addresses_len) (nb : s'.neighbours = s.neighbours) :
    wakeRank s' = wakeRank s := by
  have e1 := wakeRank_eq_core s'
  have e2 := wakeRank_eq_core s
  have d1 : (if s'.due.val < pureNextDue s' then 1 else 0) = dueFlag s' := rfl
  have d2 : (if s.due.val < pureNextDue s then 1 else 0) = dueFlag s := rfl
  rw [d1, now, arp, pureExactArpDue_congr addr nb] at e1
  rw [d2] at e2
  omega

/-- **Timers that keep the rank found the ND deadline exact and keep the
next deadline and the ND messages owed.** -/
theorem timers_same {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') (eq : nhRank s ≤ nhRank s') :
    dueFlag s = 0 ∧ pureNextDue s' = pureNextDue s ∧ knownNdCount s' = knownNdCount s := by
  have post := timers_rank_post inv hdue htm
  obtain ⟨core, unres, arp, due0, -⟩ := timers_rank inv hdue htm
  have hd := dueFlag_le s
  rw [nhRank_eq, nhRank_eq, unres, arp, due0] at eq
  have core_eq : coreWakeRank s' = coreWakeRank s := by omega
  have flag0 : dueFlag s = 0 := by omega
  have wk : wakeRank s' = wakeRank s :=
    wakeRank_eq_of_core core_eq (by rw [due0, flag0]) post.now post.arp_due post.addresses_len
      post.neighbours
  obtain ⟨f1, f2, f3, f4, -, f6, -, f8, -⟩ := post.same_rank_fields wk
  exact ⟨flag0, pureNextDue_of_nd f1 f2 f3 f4 f6 f8, knownNd_of_core core_eq f1 f2 f3 f4 f8⟩

/-- **A prune that keeps the rank keeps the next deadline and the ND
messages owed.** -/
theorem prune_same {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (eq : nhRank s ≤ nhRank s') :
    pureNextDue s' = pureNextDue s ∧ knownNdCount s' = knownNdCount s := by
  have post := prune_owed_rank_post inv hpr
  obtain ⟨core, unres, arp, due, -, -⟩ := prune_rank inv hpr
  rw [nhRank_eq, nhRank_eq, unres, arp] at eq
  have core_eq : coreWakeRank s' = coreWakeRank s := by omega
  have due_eq : dueFlag s' = dueFlag s := by omega
  have wk : wakeRank s' = wakeRank s :=
    wakeRank_eq_of_core core_eq due_eq post.now post.arp_due post.addresses_len post.neighbours
  obtain ⟨f1, f2, f3, f4, -, f6, -, f8, -⟩ := post.same_rank_fields wk
  exact ⟨pureNextDue_of_nd f1 f2 f3 f4 f6 f8, knownNd_of_core core_eq f1 f2 f3 f4 f8⟩

end LinkNoHangs

import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Lemmas.WakeProgress.WakeAfter

/-! # What `prepare`'s timers and prune leave

`prepare` moves the clock (`s1`), runs the timers when they are due and prunes the frames owed (`s3`).
Nothing is then left for the timers to do (`settle_post`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdBridge LinkLayerNdCore LinkLayerResCap

set_option autoImplicit false

namespace LinkLayerWakeProgress

variable {lm : _root_.Link.Calls.LinkMemory}

structure SettlePost (c : _root_.Link.Calls.Config) (s1 s3 : lm.State) (q3 : _root_.Link.Calls.State) : Prop where
  now_eq : s3.now = s1.now
  inv : StateInv c s3 q3
  settled : Settled s3
  asks : SolicitAtInv s1 → SolicitAtInv s3
  capacity : ResolutionCapacity s1 → ResolutionCapacity s3
  arp_kept : s3.addresses_len = s1.addresses_len ∧ s3.neighbours = s1.neighbours ∧ s3.arp_due = s1.arp_due ∧
    s1.owed_up_len.val ≤ s3.owed_up_len.val

theorem settle_post {c : _root_.Link.Calls.Config} {s s1 s2 s3 : lm.State} {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3) : ∃ q3, SettlePost c s1 s3 q3 := by
  obtain ⟨clock, timers, prune⟩ := settle
  obtain rfl := Library.ok_inj ((advance_spec s now).symm.trans clock)
  have inv1 := inv.tick _ (le_of_le_of_eq (le_max_left _ _) (advance_now_val s now).symm)
  obtain ⟨q2, post⟩ : ∃ q2, SettlePost c _ s2 q2 := by
    cases timers with
    | early ahead => exact ⟨_, rfl, inv1, .of_early inv1 (Nat.lt_of_not_ge ahead), id, id, rfl, rfl, rfl, le_rfl⟩
    | due _ run =>
      obtain ⟨_, _, q2, post⟩ := timers_spec inv1
      obtain rfl := Library.ok_inj (run.symm.trans post.run)
      obtain ⟨addresses, rows, -, due, -, up, -⟩ := post.fields_kept
      exact ⟨q2, post.now_eq, post.inv, timers_settled inv1 run, (timers_rank_post inv1 run).solicit_at_inv,
        fun cap => (timers_preserves_resCapInv ⟨cap, inv1.cache_nodup, inv1.notice_places.room⟩ run).1,
        addresses, rows, due, up⟩
  cases prune with
  | empty _ => exact ⟨q2, post⟩
  | owed _ run =>
    rw [← post.now_eq] at run
    obtain ⟨_, _, q3, pruned⟩ := prune_owed_spec post.inv
    obtain rfl := Library.ok_inj (run.symm.trans pruned.run)
    have rank := prune_owed_rank_post post.inv run
    obtain ⟨addresses, rows, -, due, up, -⟩ := pruned.fields_kept
    obtain ⟨addresses', rows', due', up'⟩ := post.arp_kept
    exact ⟨q3, rank.now.trans post.now_eq, pruned.inv, rank.settled, fun asks => rank.solicit_at_inv (post.asks asks),
      fun cap => (prune_owed_preserves_resCapInv ⟨post.capacity cap, post.inv.cache_nodup, post.inv.notice_places.room⟩
        run).1,
      addresses.trans addresses', rows.trans rows', due.trans due', up'.trans up⟩

end LinkLayerWakeProgress

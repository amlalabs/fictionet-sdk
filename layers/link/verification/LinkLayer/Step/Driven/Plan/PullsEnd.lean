import LinkLayer.Step.Driven.Notices.Calls

/-! # The notices a link hands up at one time come to an end

Each `pull` that hands a notice up first runs the link's timers and its ARP failure pass, which leave no
more notices (`countKeeper`), then hands one up: `pullsLeft` falls. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore Machines

set_option autoImplicit false

namespace LinkDriven

theorem CacheCounted.of_inv {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) : CacheCounted s where
  ready := {
    own_len := inv.own_len_le
    own_distinct := inv.own_nodup
    dad_transmits := inv.dad_one
    owed_start := inv.owed_start_lt
    owed_len := inv.owed_len_le
    owed_up_start := inv.owed_up_start_lt
    owed_up_len := inv.owed_up_len_le
    upward_notices := inv.upward_notices_le
    random := inv.random
    nonces := inv.nonces }
  next := inv.router_next.2
  distinct := inv.cache_nodup
  failed row member held failed := (inv.cache_failed row member held failed).1
  ownNonzero i hi o ho := (inv.own_nonzero i hi o ho).1
  retrans := inv.retrans_bounds.1
  reachable := inv.reachable_bounds.1

/-- **Every pull that hands a notice up lowers `pullsLeft`.** -/
theorem CacheCounted.pull_lowers {s s' : ArrayLink} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (counted : CacheCounted s) (run : linkTakes.pull s now = ok (.Up x, s')) :
    CacheCounted s' ∧ pullsLeft now s' < pullsLeft now s := by
  cases (LinkEffect.pull_owed_effect Mem _ _ _ _).mp (LinkEffect.pull_up_owed Mem s now run) with
  | @up timed swept _ _ _ _ start len passes _ _ places next count retry =>
    obtain ⟨clock, before, left⟩ := LinkLayerArp.swept_advanced (countKeeper now _) ⟨counted, le_refl _⟩ passes
    have step := LinkLayerArp.pop_owed_up_step_kept places next retry
    have ready := step.ready { before.ready with
      owed_up_len := (Nat.le_of_succ_le count.le).trans before.ready.owed_up_len }
    rw [up_capacity_spec, ok.injEq] at places
    subst places
    obtain ⟨index, ran, value⟩ := after_spec swept.owed_up_start 32#usize before.ready.owed_up_start (by scalar_tac)
    obtain rfl := Library.ok_inj (next.symm.trans ran)
    obtain ⟨frame, consumed⟩ := retryAfterPop_frame rfl count (by rw [value]; exact Nat.mod_lt _ (by decide))
      (before.ready.upward_notices.trans (by decide)) before.next retry
    have told := noticesDue_told (a := swept) (b := s') (by frame_same [frame])
    refine ⟨before.carry ready (by rw [frame]; exact before.next) (by rw [frame]) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact before.ownNonzero), ?_⟩
    have same : s'.now = swept.now := by rw [frame]
    unfold pullsLeft at left ⊢
    rw [LinkEffect.advancedLink_at clock] at left
    rw [LinkEffect.advancedLink_at (by rw [same]; exact clock)]
    omega

/-- **Every pull that hands a notice up lowers `pullsLeft`**, from a link with the invariant. -/
theorem pullsLeft_lowers {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (inv : StateInv c s q) (run : linkTakes.pull s now = ok (.Up x, s')) :
    pullsLeft now s' < pullsLeft now s :=
  ((CacheCounted.of_inv inv).pull_lowers run).2

theorem placeLeft_most (n : ArrayNd) (now : U64) (row : nd.Neighbour6) : placeLeft n now row ≤ 6 := by
  have := takenLeft_le n row
  unfold placeLeft
  split_ifs <;> omega

/-- The count starts at 99 at most. -/
theorem pullsLeft_le {s : ArrayLink} {now : U64} (up : s.owed_up_len.val ≤ 32) : pullsLeft now s ≤ 99 := by
  classical
  have notices : noticesLeft (LinkEffect.advancedLink s now) ≤ 33 := by
    unfold noticesLeft
    change s.owed_up_len.val + _ ≤ 33
    split_ifs <;> omega
  have tests : testsRunning (LinkEffect.advancedLink s now) ≤ 4 :=
    List.countP_le_length.trans ((List.length_take_le' _ _).trans_eq (by simp))
  have spent : lookupsSpent (LinkEffect.advancedLink s now) ≤ 8 := List.countP_le_length.trans_eq (by simp)
  have routers : (LinkEffect.advancedLink s now).nd.routers.val.countP (lifetimeOver (LinkEffect.advancedLink s now).now) ≤ 2 :=
    List.countP_le_length.trans_eq (by simp)
  have places := List.sum_le_length_nsmul
    ((LinkEffect.advancedLink s now).nd.cache.val.map (placeLeft (LinkEffect.advancedLink s now).nd (LinkEffect.advancedLink s now).now)) 6
    fun left member => by
      obtain ⟨row, -, rfl⟩ := List.mem_map.mp member
      exact placeLeft_most _ _ _
  simp only [List.length_map, smul_eq_mul] at places
  have eight : (LinkEffect.advancedLink s now).nd.cache.val.length = 8 := by simp
  unfold pullsLeft noticesDue
  omega

end LinkDriven

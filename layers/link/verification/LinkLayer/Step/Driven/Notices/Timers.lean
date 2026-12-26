import LinkLayer.Step.Driven.Notices.Neighbour
import LinkLayer.Effect.Discovery.TimersWalk

/-! # The timers and the ARP pass leave no more notices

An address whose test ends counted one, for the report of it. A router whose lifetime ended counted three:
one for the report of the change, and two since the entry of its address may now give its place away. A
spent ARP lookup counted its own notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect
open LinkLayerTop (bind_ok_elim bind_pair_ok_elim)

set_option autoImplicit false

namespace LinkDriven

theorem dad_timer_kept {s s' : ArrayLink} {at_ : Usize} {own : nd.Own} (inside : at_ < s.nd.own_len)
    (read : s.nd.own.val[at_.val]? = some own) (tentative : own.state = .Tentative)
    (run : discovery.Link.dad_timer Mem s s.now at_ = ok s') : CountKept s s' := by
  have ready := (LinkLayerArp.dad_timer_step_kept run).ready
  unfold discovery.Link.dad_timer at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  split at run
  · obtain ⟨_, _, asMut, run⟩ := bind_pair_ok_elim run
    obtain ⟨first, put, index, run⟩ := bind_pair_ok_elim run
    obtain ⟨_, _, asMut', run⟩ := bind_pair_ok_elim run
    obtain ⟨second, put', index', run⟩ := bind_pair_ok_elim run
    obtain ⟨_, -, run⟩ := bind_ok_elim run
    obtain ⟨_, last, owe, run⟩ := bind_pair_ok_elim run
    obtain rfl := Library.ok_inj run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut')
    obtain ⟨_, _, wrote⟩ := slice_index_mut_ok_bounds _ _ _ _ index
    obtain ⟨_, here, wrote'⟩ := slice_index_mut_ok_bounds _ _ _ _ index'
    obtain ⟨long, isOwn⟩ := List.getElem?_eq_some_iff.mp read
    have here := (congrArg (·[at_.val]?) (wrote _)).symm.trans here
    rw [List.getElem?_set_self long, Option.some.injEq] at here
    have queue := (owe_up_run Mem).mp owe
    have owed := queue_up_keeps_parts Mem queue
    have kept := LinkRecord.Keeps.trans (s := s) (cs₁ := [.ndOwn, .ndGeneration]) (by frame_same) owed
    have longer : last.owed_up_len.val ≤ s.owed_up_len.val + 1 := by
      cases (queue_up_effect Mem _ _ _ _ _).mp queue with
      | full => exact Nat.le_add_right _ _
      | queued _ _ _ _ _ _ count => exact count.le
    have due := noticesDue_beside (kept.mono (cs₂ := beside))
    have left := noticesLeft_le kept.nd_routers kept.nd_cache kept.nd_router_next kept.nd_router_told longer
    have spent : lookupsSpent last = lookupsSpent s := by unfold lookupsSpent; rw [kept.neighbours, kept.now]
    have tests : testsRunning last + 1 = testsRunning s := by
      have written : last.nd.own.val = s.nd.own.val.set at_.val { second with deadline := core.num.U64.MAX } := by
        rw [owed.nd]
        exact (wrote' _).trans ((congrArg (List.set · at_.val _) (wrote _)).trans (List.set_set ..))
      unfold testsRunning
      rw [kept.nd_own_len, written, List.take_set]
      have one := countP_set_slot isTentative (s.nd.own.val.take s.nd.own_len.val) at_.val own
        { second with deadline := core.num.U64.MAX }
        (by rw [List.getElem?_take_of_lt (by scalar_tac)]; exact read)
      simpa [isTentative, tentative, ← here] using one
    exact ⟨fun _ => kept.now, fun counted => counted.carry (ready counted.ready)
      (by rw [kept.nd_router_next]; exact counted.next) kept.nd_cache kept.nd_retrans_ms kept.nd_reachable_ms,
      fun _ => by omega⟩
  · obtain rfl := Library.ok_inj run
    exact .refl _

/-- Without `router` on the list, only the entry of its address counts more: two, for its place. -/
theorem router_gone_places {s s' : ArrayLink} {place : Nat} {router : nd.Router6}
    {routers : Std.Array nd.Router6 2#usize} (distinct : CacheNodup s) (held : router.address ≠ 0#u128)
    (list : s'.nd.routers = routers) (write : routers.val = s.nd.routers.val.set place nd.NO_ROUTER6)
    (retrans : s'.nd.retrans_ms = s.nd.retrans_ms)
    (reachable : s'.nd.reachable_ms = s.nd.reachable_ms) (read : s.nd.routers.val[place]? = some router) :
    (s.nd.cache.val.map (placeLeft s'.nd s.now)).sum ≤ (s.nd.cache.val.map (placeLeft s.nd s.now)).sum + 2 := by
  have out (row : nd.Neighbour6) : ranOut s'.nd s.now row = ranOut s.nd s.now row := by
    unfold ranOut lasts; rw [retrans, reachable]
  have other (row : nd.Neighbour6) (no : row.address ≠ router.address) :
      placeLeft s'.nd s.now row = placeLeft s.nd s.now row := by
    have listed : Listed s'.nd row.address ↔ Listed s.nd row.address := by
      unfold Listed
      rw [list, write]
      refine and_congr_right fun held => ⟨?_, ?_⟩
      · rintro ⟨r, member, same⟩
        rcases List.mem_or_eq_of_mem_set member with old | rfl
        · exact ⟨r, old, same⟩
        · exact absurd (same.symm.trans (by rw [no_router6_eq])) held
      · rintro ⟨r, member, same⟩
        obtain ⟨j, inJ, rfl⟩ := List.getElem_of_mem member
        have apart : place ≠ j := by
          rintro rfl
          rw [List.getElem?_eq_getElem inJ, Option.some.injEq] at read
          exact no (by rw [← same, read])
        exact ⟨_, List.mem_iff_getElem.mpr ⟨j, by simpa using inJ, by simp [apart]⟩, same⟩
    unfold placeLeft takenLeft
    simp only [out, listed]
  have more (row : nd.Neighbour6) : placeLeft s'.nd s.now row ≤ placeLeft s.nd s.now row + 2 := by
    have := takenLeft_le s'.nd row
    unfold placeLeft
    rw [out]
    split_ifs <;> omega
  by_cases found : ∃ row ∈ s.nd.cache.val, row.address = router.address
  · obtain ⟨row, member, same⟩ := found
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have sum := sum_set_le (before := placeLeft s.nd s.now) (after := placeLeft s'.nd s.now) (x := s.nd.cache.val[i])
      inside fun j row apart read => (other row fun is => by
        obtain ⟨inJ, rfl⟩ := List.getElem?_eq_some_iff.mp read
        exact absurd (is.trans same.symm) (distinct j i (by simpa using inJ) (by simpa using inside) apart _ _ read
          (List.getElem?_eq_getElem inside) (is ▸ held) (same ▸ held))).le
    rw [List.set_getElem_self] at sum
    have := more s.nd.cache.val[i]
    omega
  · exact (List.sum_le_sum fun row member => (other row fun is => found ⟨row, member, is⟩).le).trans (Nat.le_add_right _ _)

theorem router_timer_kept {s s' : ArrayLink} {place : Nat} {router : nd.Router6}
    {routers : Std.Array nd.Router6 2#usize} {n : ArrayNd}
    (read : s.nd.routers.val[place]? = some router) (held : router.address ≠ 0#u128)
    (over : elapsed s.now router.since router.lifetime_ms = ok true)
    (write : routers.val = s.nd.routers.val.set place nd.NO_ROUTER6)
    (drop : nd.Nd.drop_router Mem { s.nd with routers } router.address = ok n)
    (run : discovery.Link.routers_changed Mem { s with nd := n } 1#u64 = ok s') : CountKept s s' := by
  have dropped := drop_router_frame Mem drop
  have gone : LinkRecord.Keeps [.ndRouters, .ndDests] s { s with nd := n } := by frame_same [dropped]
  have changed := routers_changed_keeps_parts Mem run
  have kept := gone.trans changed
  have list : s'.nd.routers = routers := by rw [changed.nd_routers, dropped]
  refine .of fun counted => ?_
  obtain ⟨after, left⟩ := routers_changed_told run (counted.carry (counted.ready.unread (by rw [dropped]; rfl))
    (by rw [gone.nd_router_next]; exact counted.next) gone.nd_cache gone.nd_retrans_ms gone.nd_reachable_ms)
  refine ⟨fun _ => kept.now, fun _ => after, fun _ => ?_⟩
  have one := countP_set_slot (lifetimeOver s.now) s.nd.routers.val place router nd.NO_ROUTER6 read
  rw [elapsed_spec, ok.injEq] at over
  have places := router_gone_places counted.distinct held list write kept.nd_retrans_ms kept.nd_reachable_ms read
  have held' : s.owed_up_len.val ≤ noticesLeft s := Nat.le_add_right _ _
  change noticesLeft s' ≤ s.owed_up_len.val + 1 at left
  unfold noticesDue testsRunning lookupsSpent
  rw [kept.nd_own, kept.nd_own_len, kept.neighbours, kept.now, kept.nd_cache, list, write]
  simp only [lifetimeOver, no_router6_eq, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq,
    held, not_false_eq_true, over, ite_true, Bool.and_true] at one ⊢
  omega

/-- An entry kept with its timer started anew. -/
theorem restart_kept {s s' : ArrayLink} {place : Nat} {row new : nd.Neighbour6} (w : RowWritten s s' place row new)
    (ready : LinkReady s → LinkReady s') (named : new.address = row.address)
    (entry : new.entry = row.entry) (failed : new.failed = row.failed)
    (since : new.since = s.now) : CountKept s s' := by
  refine .of fun counted => ?_
  have distinct : CacheNodup s' := cacheNodup_set_same_addr counted.distinct w.read w.write named
  have after : CacheCounted s' := counted.written w (ready counted.ready) distinct fun some lost => by
    rw [entry]
    exact counted.failed row (List.mem_of_getElem? w.read) (named ▸ some) (failed ▸ lost)
  refine ⟨fun _ => w.kept.now, fun _ => after, fun _ => ?_⟩
  have due := w.due_same_router counted.distinct distinct fun _ _ => by
    unfold Known; rw [named, entry, failed]
  have less : placeLeft s'.nd s'.now new ≤ placeLeft s.nd s.now row := by
    by_cases gone : row.address = 0#u128 ∨ row.failed = true
    · rw [placeLeft_empty gone, placeLeft_empty (by rwa [named, failed])]
    · rw [placeLeft_restarted after (by rw [named]; exact (not_or.mp gone).1)
        (by rw [failed]; exact Bool.eq_false_iff.mpr (not_or.mp gone).2) (since.trans w.kept.now.symm),
        takenLeft_congr (a := s.nd) w.kept.nd_routers named (by rw [entry])]
      exact takenLeft_le_placeLeft gone
  omega

theorem timer_step_kept {now : U64} {s s' : ArrayLink} (step : LinkLayerArp.TimerStep now s s') (clock : s.now = now) :
    CountKept s s' := by
  subst clock
  cases step with
  | dad inside read tentative run => exact dad_timer_kept inside read tentative run
  | unsendable read _ write kept =>
    exact restart_kept ⟨read, write, kept.mono⟩ (·.unread (by simp only [readyParts, kept.nd_own, kept.nd_own_len,
      kept.nd_dad_transmits, kept.owed_start, kept.owed_len, kept.owed_up_start, kept.owed_up_len,
      kept.upward_notices, kept.nd_random, kept.nd_nonces])) rfl rfl rfl rfl
  | neighbour read held run => exact neighbour_timer_kept read held run
  | router read held over write drop run => exact router_timer_kept read held over write drop run
  | due => exact .unread (by frame_same) (·.unread)

theorem timers_kept {s s' : ArrayLink} (run : discovery.Link.timers Mem s s.now = ok s') : CountKept s s' := by
  refine .of fun counted => ?_
  have walk := LinkLayerArp.timers_walk run
  clear run
  induction walk with
  | refl => exact .refl s
  | tail _ step before => exact before.trans (timer_step_kept step (before.now counted))

theorem arp_scan_kept {now : U64} {index : Nat} {s s' : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now index s s' failed) (clock : now.val ≤ s.now.val) : CountKept s s' := by
  induction scan with
  | done => exact .refl _
  | skip _ _ _ rest => exact rest clock
  | @expire index s updated final row failed step _ rest =>
    have kept : LinkRecord.Keeps [.neighbours, .owedUp, .owedUpLen] s updated := by frame_same [step.fields]
    refine .trans ?_ (rest (by rw [kept.now]; exact clock))
    refine ⟨fun _ => kept.now, fun counted => counted.carry ?_ (by rw [kept.nd]; exact counted.next) (by rw [kept.nd])
      (by rw [kept.nd]) (by rw [kept.nd]), fun _ => ?_⟩
    · have room := step.room
      have longer := step.length
      rw [step.fields]
      exact { counted.ready with owed_up_len := by change updated.owed_up_len.val ≤ 32; omega }
    · have due := noticesDue_beside (kept.mono (cs₂ := beside))
      have left := noticesLeft_le (by rw [kept.nd]) (by rw [kept.nd]) (by rw [kept.nd]) (by rw [kept.nd]) step.length.le
      have tests : testsRunning updated = testsRunning s := by unfold testsRunning; rw [kept.nd]
      have spent : lookupsSpent updated + 1 = lookupsSpent s := by
        classical
        unfold lookupsSpent
        rw [kept.now, step.neighbours]
        have one := countP_set_slot (fun row => decide (ArpFailureDue row s.now)) s.neighbours.val index row
          (LinkEffect.failedRow row (core.num.U64.saturating_add now s.unreachable_ms)) step.entry
        obtain ⟨waits, asked, over, remembered⟩ := step.due
        have later : ArpFailureDue row s.now := ⟨waits, asked, by
          rw [LinkLayerArp.spaced_spec, ok.injEq] at over ⊢
          generalize row.asked = asked at over ⊢
          cases asked with
          | Never => rfl
          | At _ => simp only [decide_eq_true_eq] at over ⊢; omega, Nat.le_trans remembered clock⟩
        rwa [ite_eq_left (decide_eq_true later), ite_eq_right (by simp)] at one
      omega

end LinkDriven

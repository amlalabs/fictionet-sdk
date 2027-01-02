import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Effect.Discovery.Unsendable6
import LinkLayer.Step.Driven.Notices.Neighbour
import LinkLayer.Effect.Discovery.TimersWalk
import LinkLayer.Lemmas.Nd.Owned
import LinkLayer.Inv.State.Awaits

/-! # The timers and the ARP pass leave no more notices

An address whose test ends counted one, for the report of it. A router whose lifetime ended counted three:
one for the report of the change, and two since the entry of its address may now give its place away. A
spent ARP lookup counted its own notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect
open LinkLayerTop (bind_ok_elim bind_pair_ok_elim)

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

theorem dad_timer_kept {s s' : lm.State} {at_ : Usize} {own : nd.Own} (inside : at_ < s.nd.own_len)
    (read : s.nd.own.val[at_.val]? = some own) (tentative : own.state = .Tentative)
    (run : discovery.Link.dad_timer lm.mem s s.now at_ = ok s') : CountKept s s' := by
  have ready := (LinkLayerArp.dad_timer_step_kept run).ready
  cases (dad_timer_effect read).mp run with
  | waits => exact .refl _
  | ends _ owe =>
    have queue := (owe_up_run lm.mem).mp owe
    have owed := queue_up_keeps_parts lm.mem queue
    have kept := LinkRecord.Keeps.trans (s := s) (cs₁ := [.ndOwn, .ndGeneration, .due]) (by frame_same [assignOwn]) owed
    have written : s'.nd.own.val = s.nd.own.val.set at_.val (assignedRow own) := by
      rw [owed.nd]
      exact Array.set_val_eq ..
    have longer : s'.owed_up_len.val ≤ s.owed_up_len.val + 1 := by
      cases (queue_up_effect lm.mem _ _ _ _ _).mp queue with
      | full => exact Nat.le_add_right _ _
      | queued _ _ _ _ _ count => exact count.le
    have left := noticesLeft_le kept.nd_routers kept.nd_cache kept.nd_router_next kept.nd_router_told longer
    have spent : lookupsSpent s' = lookupsSpent s := by unfold lookupsSpent; rw [kept.neighbours, kept.now]
    have tests : testsRunning s' + 1 = testsRunning s := by
      unfold testsRunning
      rw [kept.nd_own_len, written, List.take_set]
      have one := countP_set_slot isTentative (s.nd.own.val.take s.nd.own_len.val) at_.val own (assignedRow own)
        (by rw [List.getElem?_take_of_lt (by scalar_tac)]; exact read)
      simpa [isTentative, tentative, assignedRow] using one
    have ownNz (counted : CacheCounted s) :
        ∀ i < s'.nd.own_len.val, ∀ o, s'.nd.own.val[i]? = some o → o.address ≠ 0#u128 := by
      intro i hi o ho
      rw [kept.nd_own_len] at hi
      rw [written] at ho
      by_cases h : at_.val = i
      · subst h
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at ho
        rw [← ho]
        exact counted.ownNonzero at_.val (by scalar_tac) own read
      · rw [List.getElem?_set_ne h] at ho
        exact counted.ownNonzero i hi o ho
    have source (counted : CacheCounted s) : noSource s'.nd = true → noSource s.nd = true := by
      intro noSrc
      have zero : sourceIn (s'.nd.own.val.take s'.nd.own_len.val) = 0#u128 := by
        simpa [noSource] using noSrc
      have used' : ∀ o ∈ s'.nd.own.val.take s'.nd.own_len.val, o.address ≠ 0#u128 := by
        intro o ho
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hjLen : j < s'.nd.own_len.val := by simp only [List.length_take] at hj; omega
        have hjVal : j < s'.nd.own.val.length := by simp only [List.length_take] at hj; omega
        rw [List.getElem_take]
        exact ownNz counted j hjLen _ (List.getElem?_eq_getElem hjVal)
      have used : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ 0#u128 := by
        intro o ho
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hjLen : j < s.nd.own_len.val := by simp only [List.length_take] at hj; omega
        have hjVal : j < s.nd.own.val.length := by simp only [List.length_take] at hj; omega
        rw [List.getElem_take]
        exact counted.ownNonzero j hjLen _ (List.getElem?_eq_getElem hjVal)
      have none' := (sourceIn_eq_zero used').mp zero
      simpa [noSource] using (sourceIn_eq_zero used).mpr fun o ho => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hjLen : j < s.nd.own_len.val := by simp only [List.length_take] at hj; omega
        have hjVal : j < s.nd.own.val.length := by simp only [List.length_take] at hj; omega
        by_cases h : at_.val = j
        · subst h
          have eq : (s.nd.own.val.take s.nd.own_len.val)[at_.val]'hj = own := by
            rw [List.getElem_take]
            have := List.getElem?_eq_getElem hjVal
            rw [read, Option.some.injEq] at this
            exact this.symm
          rw [eq]; simp [isAssigned, tentative]
        · have mem' : (s.nd.own.val.take s.nd.own_len.val)[j]'hj ∈ s'.nd.own.val.take s'.nd.own_len.val := by
            refine List.mem_of_getElem? (i := j) ?_
            rw [List.getElem?_take_of_lt (by rw [kept.nd_own_len]; exact hjLen), written,
              List.getElem?_set_ne h, List.getElem?_eq_getElem hjVal, List.getElem_take]
          exact none' _ mem'
    exact ⟨fun _ => kept.now, fun counted => counted.carry (ready counted.ready)
      (by rw [kept.nd_router_next]; exact counted.next) kept.nd_cache kept.nd_reachable_ms
      (ownNz counted),
      fun counted => by
        have due := noticesDue_beside_le (kept.mono (cs₂ := beside)) (source counted)
        omega⟩

/-- Without `router` on the list, only the entry of its address counts more: two, for its place. -/
theorem router_gone_places {s s' : lm.State} {place : Nat} {router : nd.Router6}
    {routers : Std.Array nd.Router6 2#usize} (distinct : CacheNodup s) (held : router.address ≠ 0#u128)
    (list : s'.nd.routers = routers) (write : routers.val = s.nd.routers.val.set place nd.NO_ROUTER6)
    (retrans : s'.nd.retrans_ms = s.nd.retrans_ms)
    (reachable : s'.nd.reachable_ms = s.nd.reachable_ms)
    (own : s'.nd.own = s.nd.own) (ownLen : s'.nd.own_len = s.nd.own_len)
    (read : s.nd.routers.val[place]? = some router) :
    (s.nd.cache.val.map (placeLeft s'.nd s.now)).sum ≤ (s.nd.cache.val.map (placeLeft s.nd s.now)).sum + 2 := by
  have out (row : nd.Neighbour6) : ranOut s'.nd s.now row = ranOut s.nd s.now row := by
    unfold ranOut lasts; rw [retrans, reachable]
  have src : noSource s'.nd = noSource s.nd := by unfold noSource; rw [own, ownLen]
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
    simp only [out, listed, src]
  have more (row : nd.Neighbour6) : placeLeft s'.nd s.now row ≤ placeLeft s.nd s.now row + 2 := by
    have := takenLeft_le s'.nd row
    unfold placeLeft
    rw [out, src]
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

theorem router_timer_kept {s s' : lm.State} {place : Nat} {router : nd.Router6}
    {routers : Std.Array nd.Router6 2#usize} {n : lm.NdState}
    (read : s.nd.routers.val[place]? = some router) (held : router.address ≠ 0#u128)
    (over : elapsed s.now router.since router.lifetime_ms = ok true)
    (write : routers.val = s.nd.routers.val.set place nd.NO_ROUTER6)
    (drop : nd.Nd.drop_router lm.mem { s.nd with routers } router.address = ok n)
    (run : discovery.Link.routers_changed lm.mem { s with nd := n } 1#u64 = ok s') : CountKept s s' := by
  have dropped := drop_router_frame lm.mem drop
  have gone : LinkRecord.Keeps [.ndRouters, .ndDests] s { s with nd := n } := by frame_same [dropped]
  have changed := routers_changed_keeps_parts lm.mem run
  have kept := gone.trans changed
  have list : s'.nd.routers = routers := by rw [changed.nd_routers, dropped]
  refine .of fun counted => ?_
  obtain ⟨after, left⟩ := routers_changed_told run (counted.carry (counted.ready.unread (by rw [dropped]; rfl))
    (by rw [gone.nd_router_next]; exact counted.next) gone.nd_cache gone.nd_reachable_ms
    (by rw [gone.nd_own, gone.nd_own_len]; exact counted.ownNonzero))
  refine ⟨fun _ => kept.now, fun _ => after, fun _ => ?_⟩
  have one := countP_set_slot (lifetimeOver s.now) s.nd.routers.val place router nd.NO_ROUTER6 read
  rw [elapsed_spec, ok.injEq] at over
  have places := router_gone_places counted.distinct held list write kept.nd_retrans_ms kept.nd_reachable_ms
    kept.nd_own kept.nd_own_len read
  have held' : s.owed_up_len.val ≤ noticesLeft s := Nat.le_add_right _ _
  change noticesLeft s' ≤ s.owed_up_len.val + 1 at left
  unfold noticesDue testsRunning lookupsSpent
  rw [kept.nd_own, kept.nd_own_len, kept.neighbours, kept.now, kept.nd_cache, list, write]
  simp only [lifetimeOver, no_router6_eq, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq,
    held, not_false_eq_true, over, ite_true, Bool.and_true] at one ⊢
  omega

/-- An entry kept with its timer started anew and no pending solicitation. -/
theorem restart_kept {s s' : lm.State} {place : Nat} {row new : nd.Neighbour6} (w : RowWritten s s' place row new)
    (ready : LinkReady s → LinkReady s') (named : new.address = row.address)
    (entry : new.entry = row.entry) (failed : new.failed = row.failed)
    (since : new.since = s.now) (quiet : new.want_ns = .Nothing) : CountKept s s' := by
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
        (by rw [failed]; exact Bool.eq_false_iff.mpr (not_or.mp gone).2) (since.trans w.kept.now.symm)
        (.inl (by unfold wantsNs; rw [quiet])),
        takenLeft_congr (a := s.nd) w.kept.nd_routers named (by rw [entry])]
      exact takenLeft_le_placeLeft gone
  omega

/-- Ending an unsendable solicitation leaves no more notices. -/
theorem unsendable6_kept {s s' : lm.State} {place : Usize}
    (noZero : ∀ row, s.nd.cache.val[place.val]? = some row → row.address = 0#u128 → row.want_ns = .Nothing)
    (run : discovery.Link.unsendable6 lm.mem s s.now place = ok s') : CountKept s s' := by
  obtain ⟨row, read, step⟩ := unsendable6_run run
  cases step with
  | stays | full => exact .refl s
  | @ends told _ unsendable giveUp forget =>
    have held : row.address ≠ 0#u128 := fun zero => unsendable.wants (noZero row read zero)
    obtain ⟨keptGive, gave⟩ := no_source_told giveUp
    obtain ⟨oldRow, read', emptied, keptForget⟩ := forget6_fields forget
    have readTold : told.nd.cache.val[place.val]? = some row := by rw [keptGive.nd]; exact read
    obtain rfl : row = oldRow := Option.some.inj (readTold.symm.trans read')
    have w : RowWritten told s' place.val row nd.NO_NEIGHBOUR6 := ⟨read', emptied, keptForget.mono⟩
    have empty : nd.NO_NEIGHBOUR6.address = 0#u128 := by rw [no_neighbour6_eq]
    refine .of fun counted => ?_
    have countedTold := gave.counted counted
    have distinct : CacheNodup s' := cacheNodup_set_zero countedTold.distinct emptied
    have readyForget : LinkReady s' := countedTold.ready.unread (by
      simp only [readyParts, keptForget.nd_own, keptForget.nd_own_len, keptForget.nd_dad_transmits,
        keptForget.owed_start, keptForget.owed_len, keptForget.owed_up_start, keptForget.owed_up_len,
        keptForget.upward_notices, keptForget.nd_random, keptForget.nd_nonces,
        keptForget.nd_retrans_ms, keptForget.neighbours, keptForget.owed_up, emptied, List.length_set, tablePlaces])
    have after : CacheCounted s' := countedTold.written w readyForget distinct fun h => absurd empty h
    refine ⟨fun _ => keptForget.now.trans keptGive.now, fun _ => after, fun _ => ?_⟩
    have notice := gave.due counted
    by_cases failed : row.failed = true
    · have notLooks : ¬ LooksUp row := fun looks => by rw [looks.2] at failed; cases failed
      rw [ite_eq_right (by simp [notLooks])] at notice
      have due := w.due_same_router countedTold.distinct distinct fun _ _ => by
        unfold Known; simp [failed, empty]
      rw [placeLeft_empty (.inl empty), placeLeft_empty (.inr failed)] at due
      omega
    · have live : row.failed = false := Bool.eq_false_iff.mpr failed
      have srcEq := assigned_source_eq s.nd counted.ready.own_len
      have srcZero : sourceIn (s.nd.own.val.take s.nd.own_len.val) = 0#u128 :=
        Library.ok_inj (srcEq.symm.trans unsendable.source)
      have noSrc : noSource told.nd = true := by
        unfold noSource; rw [keptGive.nd, srcZero]; decide
      have wants : wantsNs row = true := by
        cases h : row.want_ns with
        | Nothing => exact absurd h unsendable.wants
        | Multicast | Unicast => simp [wantsNs, h]
      have cost : placeLeft told.nd told.now row = 4 + takenLeft told.nd row := by
        unfold placeLeft
        rw [ite_eq_right (by simp [held, live]), wants, noSrc]
        simp
      have due := w.due
      rw [placeLeft_empty (.inl empty), cost] at due
      have bound : (if true ∧ LooksUp row then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega

theorem timer_step_kept {now : U64} {s s' : lm.State} (step : LinkLayerArp.TimerStep now s s') (clock : s.now = now) :
    CountKept s s' := by
  subst clock
  cases step with
  | dad inside read tentative run => exact dad_timer_kept inside read tentative run
  | @neighbour place row timed _ read held timer run =>
    rcases timer with rfl | ⟨-, timer⟩
    · exact unsendable6_kept (fun r read' zero => absurd zero (Option.some.inj (read'.symm.trans read) ▸ held)) run
    · refine .of fun counted => ?_
      have first := neighbour_timer_kept read held timer
      refine first.trans ?_
      rw [← first.now counted] at run
      refine unsendable6_kept (fun r read' zero => ?_) run
      cases neighbour_timer_held counted.distinct read held timer with
      | same is =>
        subst is
        exact absurd zero (Option.some.inj (read'.symm.trans read) ▸ held)
      | fails _ _ _ fail =>
        rcases fail_resolution6_steps counted.distinct (by simpa using (List.getElem?_eq_some_iff.mp read).1) read rfl held fail with
          rfl | ⟨s1, s2, mid, deadline, queue, drop, marked, write, pass⟩
        · exact absurd zero (Option.some.inj (read'.symm.trans read) ▸ held)
        · have sameNd : s2.nd = s.nd := (drop_owed_na_to_keeps_parts lm.mem drop).nd.trans (queue_up_keeps_parts lm.mem queue).nd
          have cache : timed.nd.cache.val = s.nd.cache.val.set place.val (failedRow row deadline) := by
            rw [(pass_router_keeps_parts lm.mem pass).nd_cache, write, sameNd]
          rw [cache, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at read'
          rw [← read'] at zero
          exact absurd zero held
      | forgets w _ _ =>
        rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at read'
        rw [← read', no_neighbour6_eq]
      | restarts w named _ _ _ _ =>
        rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at read'
        rw [← read', named] at zero
        exact absurd zero held
  | router read held over write drop run => exact router_timer_kept read held over write drop run
  | due => exact .unread (by frame_same) (·.unread)

theorem timers_kept {s s' : lm.State} (run : discovery.Link.timers lm.mem s s.now = ok s') : CountKept s s' := by
  refine .of fun counted => ?_
  have walk := LinkLayerArp.timers_walk run
  clear run
  induction walk with
  | refl => exact .refl s
  | tail _ step before => exact before.trans (timer_step_kept step (before.now counted))

theorem arp_scan_kept {now : U64} {index : Nat} {s s' : lm.State} {failed : List U32}
    (scan : ArpFailureScan now index s s' failed) (clock : now.val ≤ s.now.val) : CountKept s s' := by
  induction scan with
  | done => exact .refl _
  | skip _ _ _ rest => exact rest clock
  | @expire index s updated final row failed step _ rest =>
    have kept : LinkRecord.Keeps [.neighbours, .owedUp, .owedUpLen] s updated := by frame_same [step.fields]
    refine .trans ?_ (rest (by rw [kept.now]; exact clock))
    refine ⟨fun _ => kept.now, fun counted => counted.carry ?_ (by rw [kept.nd]; exact counted.next) (by rw [kept.nd])
      (by rw [kept.nd]) (by rw [kept.nd]; exact counted.ownNonzero), fun _ => ?_⟩
    · have rest : LinkReady { updated with owed_up_len := s.owed_up_len } := counted.ready.unread (by
        simp only [readyParts, kept.nd, kept.owed_start, kept.owed_len, kept.owed_up_start, kept.upward_notices, tablePlaces,
          step.places, step.neighbours, List.length_set])
      exact { rest with
        owed_up_len := by rw [step.length, step.places]; exact step.room
        enough_places := rest.enough_places.same rfl }
    · have due := noticesDue_beside (kept.mono (cs₂ := beside)) (by unfold noSource; rw [kept.nd])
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

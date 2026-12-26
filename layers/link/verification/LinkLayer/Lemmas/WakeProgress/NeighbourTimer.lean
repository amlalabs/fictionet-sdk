import LinkLayer.Effect.Discovery.FinishApply6
import LinkLayer.Lemmas.Nd.Bridge.Base.CachePass
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Lemmas.WakeProgress.Rank

/-! # The timers of neighbors leave less to do

`Lighter s s'`: the rank fell from `s` to `s'`, or nothing changed. A timer writes one row, a lighter one
(`Lighter.of_row`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkLayerProgress LinkLayerResCap LinkEffect

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- The rank of `s'` is lower than that of `s`, or the two are the same. -/
structure Lighter (s s' : ArrayLink) : Prop where
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  same : coreWakeRank s' = coreWakeRank s → s' = s
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  rows_le : ∀ (j : Nat) (a b : nd.Neighbour6), s.nd.cache.val[j]? = some a → s'.nd.cache.val[j]? = some b →
    cacheSlotWeight b ≤ cacheSlotWeight a

variable {s s₁ s' : ArrayLink} {now : U64} {row : nd.Neighbour6}

theorem Lighter.refl (s : ArrayLink) : Lighter s s :=
  ⟨le_rfl, fun _ => rfl, le_rfl, fun _ _ _ read again => by rw [Option.some.inj (read.symm.trans again)]⟩

theorem Lighter.trans (first : Lighter s s₁) (second : Lighter s₁ s') : Lighter s s' where
  rank_le := second.rank_le.trans first.rank_le
  same equal := by
    have := first.rank_le
    have := second.rank_le
    exact (second.same (by omega)).trans (first.same (by omega))
  owed_len_le := second.owed_len_le.trans first.owed_len_le
  rows_le j a b readA readB := by
    have inside : j < s₁.nd.cache.val.length := by simpa using (List.getElem?_eq_some_iff.mp readA).1
    have mid := List.getElem?_eq_getElem inside
    exact (second.rows_le j _ b mid readB).trans (first.rows_le j a _ readA mid)

/-- One row became lighter and no frame more is owed. -/
theorem Lighter.of_row {slot : Nat} {new : nd.Neighbour6} (read : s.nd.cache.val[slot]? = some row)
    (written : s'.nd.cache.val = s.nd.cache.val.set slot new) (lighter : cacheSlotWeight new < cacheSlotWeight row)
    (kept : LinkRecord.Keeps [.ndCache, .ndNsUnheld, .ndRouterNext, .ndGeneration, .ndRouterTold, .due, .owed,
      .owedStart, .owedLen, .owedUp, .owedUpLen, .resolutionSerial] s s')
    (owed : s'.owed_len.val ≤ s.owed_len.val) (known : knownNdCount s' ≤ knownNdCount s) : Lighter s s' := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp read
  have sum := list_sum_map_set cacheSlotWeight s.nd.cache.val slot new inside
  have less : coreWakeRank s' < coreWakeRank s := by
    unfold coreWakeRank
    rw [kept.nd_solicit_at, kept.nd_routers, kept.nd_own, kept.nd_own_len, written]
    omega
  refine ⟨less.le, fun equal => absurd equal less.ne, owed, fun j a b readA readB => ?_⟩
  rw [written, List.getElem?_set] at readB
  split at readB
  · subst_vars
    rw [List.getElem?_eq_getElem inside, Option.some.injEq] at readA
    rw [Option.some.injEq] at readB
    exact readA ▸ readB ▸ lighter.le
  · rw [Option.some.inj (readA.symm.trans readB)]

theorem finish_apply6_known_le {place : Usize} (run : discovery.Link.finish_apply6 Mem s now place row = ok s')
    (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8) : knownNdCount s' ≤ knownNdCount s := by
  obtain ⟨mid, kept, settles⟩ := finish_apply6_settles Mem run
  have fewer := (resolve_owed_na_count (fun | .Arp _ => false | .Nd _ => true) (fun _ _ => rfl) settles
    (by rw [kept.owed_start]; exact start) (by rw [kept.owed_len]; exact len)).2.2
  exact fewer.trans_eq (knownNdCount_congr kept.owed kept.owed_start kept.owed_len)

theorem fail_resolution6_lighter {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {slot : Nat} (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128) (live : row.failed = false)
    (looked : row.entry.reach = .Incomplete)
    (run : discovery.Link.fail_resolution6 Mem s now row.address = ok s') : Lighter s s' := by
  have inside : slot < 8 := by simpa using (List.getElem?_eq_some_iff.mp read).1
  rcases fail_resolution6_steps inv.cache_nodup inside read rfl held run with
    rfl | ⟨s1, s2, mid, deadline, queued, dropped, marked, written, passed⟩
  · exact .refl _
  have queued := queue_up_keeps_parts Mem queued
  have passed := pass_router_keeps_parts Mem passed
  have settled := drop_owed_na_to_keeps_parts Mem dropped
  obtain ⟨_, again, -, -, shorter, kept⟩ := drop_owed_na_to_spec s1 row.address
    (by rw [queued.owed_start]; exact inv.owed_start_lt) (by rw [queued.owed_len]; exact inv.owed_len_le)
  obtain rfl := Library.ok_inj (dropped.symm.trans again)
  have tail := marked.trans passed
  refine .of_row (new := failedRow row deadline) read (by rw [passed.nd_cache, written, settled.nd, queued.nd])
    (cacheSlotWeight_fail row deadline held live (.inl looked) (inv.cache_fields row (List.mem_of_getElem? read) held).sent_le)
    ((queued.trans settled).trans tail).mono (by rw [tail.owed_len, ← queued.owed_len]; exact shorter) ?_
  rw [knownNdCount_congr tail.owed tail.owed_start tail.owed_len,
    ← knownNdCount_congr queued.owed queued.owed_start queued.owed_len]
  unfold knownNdCount
  rw [kept]
  exact List.filter_sublist.countP_le

/-- `apply6` for an address the cache holds: its row is failed, emptied or rewritten. -/
theorem apply6_lighter {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {slot : Nat} (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    {after : Option nd.Entry} {actions : nd.Actions} (keeps : actions.routers = .Keep)
    (fails : actions.queued = .Unreachable → row.failed = false ∧ row.entry.reach = .Incomplete)
    (gone : after = none → cacheSlotWeight nd.NO_NEIGHBOUR6 < cacheSlotWeight row)
    (changed : ∀ new : nd.Neighbour6, new.address = row.address → new.failed = false → after = some new.entry →
      (actions.solicit ≠ .Nothing → row.failed = false → new.entry.reach = row.entry.reach →
        new.sent = row.sent ∧ new.want_ns = actions.solicit) → cacheSlotWeight new < cacheSlotWeight row)
    (run : discovery.Link.apply6 Mem s now row.address after actions .No = ok s') : Lighter s s' := by
  cases (apply6_effect Mem _ _ _ _ _ _ _).mp run with
  | unreachable routers queued fail =>
    cases routers with
    | remove removed => rw [keeps] at removed; cases removed
    | keep =>
      obtain ⟨live, looked⟩ := fails queued
      exact fail_resolution6_lighter inv read held live looked fail
  | kept settle rest =>
    obtain ⟨same, rfl, eight, size⟩ := apply6_held_settle inv.cache_nodup read held keeps settle
    obtain rfl := same.symm
    cases rest with
    | full missing | exhaustedFresh missing | evictRefused missing | fresh missing =>
      exact absurd (congrArg UScalar.val missing) (by omega)
    | absent | exhaustedUpdate => exact .refl _
    | forget _ forgotten =>
      obtain ⟨_, _, emptied, kept⟩ := forget6_fields forgotten
      exact .of_row read emptied (gone rfl) kept.mono (by rw [kept.owed_len])
        (knownNdCount_congr kept.owed kept.owed_start kept.owed_len).le
    | @update en _ _ s₂ _ _ _ _ _ _ resolved _ _ place =>
      obtain rfl : s = s₂ := by cases place.evict with
        | note fresh => cases fresh
        | keep => rfl
      have serial := resolution_for_state Mem place.allocation
      have post := finish_apply6_cache_update place.finish
      have kept : LinkRecord.Keeps [.resolutionSerial] s resolved := by frame_same [serial]
      have written := post.cache_set
      rw [kept.nd_cache] at written
      refine .of_row read written (changed _ rfl rfl rfl ?_) (kept.trans post.keeps).mono
        (post.owed_len_le.trans_eq (by rw [kept.owed_len]))
        ((finish_apply6_known_le place.finish (by rw [kept.owed_start]; exact inv.owed_start_lt)
          (by rw [kept.owed_len]; exact inv.owed_len_le)).trans_eq
          (knownNdCount_congr kept.owed kept.owed_start kept.owed_len))
      intro asks live reach
      obtain rfl := Library.ok_inj ((array_as_ref_eq _).symm.trans place.slice)
      have found := (slice_index_ok_bounds s.nd.cache _ _ place.row).2
      obtain rfl := Option.some.inj (read.symm.trans found)
      obtain rfl := Library.ok_inj ((same_reach_spec _ _).symm.trans place.sameReach)
      have still : apply6Moved false row (decide (row.entry.reach = en.reach)) = false := by
        simp [apply6Moved, live, show en.reach = row.entry.reach from reach]
      have solicits : apply6Solicits actions.solicit = true := by
        cases solicit : actions.solicit <;> simp_all [apply6Solicits]
      refine ⟨?_, by simp [apply6WantNs, solicits]⟩
      cases place.stamp with
      | stamp => simp [still]
      | keep => rfl

theorem cacheSlotWeight_looks_le (row : nd.Neighbour6) (looks : row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe) :
    cacheSlotWeight row ≤ 18 := by
  unfold cacheSlotWeight
  split_ifs
  · omega
  · omega
  · rcases looks with looks | looks <;> rw [looks] <;> cases row.want_ns <;> dsimp only <;> omega

theorem neighbour_timer_lighter {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {slot : Nat} (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128) (waits : row.want_ns = .Nothing)
    (run : discovery.Link.neighbour_timer Mem s now row = ok s') : Lighter s s' := by
  have sent := (inv.cache_fields row (List.mem_of_getElem? read) held).sent_le
  unfold discovery.Link.neighbour_timer at run
  split at run
  · rename_i failed
    exact apply6_lighter inv read held (by simp [no_actions_eq]) (by simp [no_actions_eq])
      (fun _ => cacheSlotWeight_expire row held failed) (fun _ _ _ none_ => by cases none_) run
  rename_i live
  have live : row.failed = false := by simpa using live
  cases reach : row.entry.reach <;> simp only [reach] at run
  case Stale => exact Library.ok_inj run ▸ .refl s
  all_goals
    obtain ⟨over, -, run⟩ := Library.bind_ok_inv run
    split at run
    case isFalse => exact Library.ok_inj run ▸ .refl s
    obtain ⟨⟨after, actions⟩, step, run⟩ := Library.bind_ok_inv run
    replace run : discovery.Link.apply6 Mem s now row.address after actions .No = ok s' := run
  case isFalse.Reachable.isTrue =>
    rw [nud_step_reachable_timeout reach] at step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
    refine apply6_lighter inv read held (by simp [no_actions_eq]) (by simp [no_actions_eq]) (fun none_ => by cases none_)
      (fun new address alive entry _ => ?_) run
    rw [Option.some.injEq] at entry
    simp [cacheSlotWeight, address, held, alive, live, reach, ← entry]
  case isFalse.Delay.isTrue =>
    rw [nud_step_delay_timeout reach] at step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
    refine apply6_lighter inv read held (by simp [no_actions_eq]) (by simp [no_actions_eq]) (fun none_ => by cases none_)
      (fun new _ _ entry _ => (cacheSlotWeight_looks_le new (.inr ?_)).trans_lt ?_) run
    · rw [← Option.some.inj entry]
    · simp [cacheSlotWeight, held, live, reach]
  all_goals
    have looks : row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe := by simp [reach]
    have resends {actions : nd.Actions} (asks : actions.solicit ≠ .Nothing) (new : nd.Neighbour6)
        (address : new.address = row.address) (alive : new.failed = false) (entry : some row.entry = some new.entry)
        (again : actions.solicit ≠ .Nothing → row.failed = false → new.entry.reach = row.entry.reach →
          new.sent = row.sent ∧ new.want_ns = actions.solicit) : cacheSlotWeight new < cacheSlotWeight row := by
      rw [Option.some.injEq] at entry
      obtain ⟨sent, want⟩ := again asks live (by rw [entry])
      have one := cacheSlotWeight_retrans_want_ns row actions.solicit held live looks waits asks
      have two : cacheSlotWeight new = cacheSlotWeight { row with want_ns := actions.solicit } := by
        simp only [cacheSlotWeight, address, alive, live, ← entry, sent, want]
      omega
    have ends := cacheSlotWeight_delete row held live looks sent
    cases (nud_step_effect _ _ _).mp step with
    | retrans again =>
      cases retrans_timeout_to_run _ _ _ again with
      | incompleteResend _ _ solicit | probeResend _ _ solicit =>
        rw [soliciting_eq, ok.injEq] at solicit
        subst solicit
        exact apply6_lighter inv read held (by simp [no_actions_eq]) (by simp [no_actions_eq])
          (fun none_ => by cases none_) (resends (by simp)) run
      | incompleteUnreachable looked =>
        exact apply6_lighter inv read held (by simp [no_actions_eq]) (fun _ => ⟨live, looked⟩) (fun _ => by omega)
          (fun _ _ _ none_ => by cases none_) run
      | probeUnreachable =>
        exact apply6_lighter inv read held (by simp [no_actions_eq]) (by simp [no_actions_eq]) (fun _ => by omega)
          (fun _ _ _ none_ => by cases none_) run
      | idle other => simp [reach] at other

theorem unsendable6_lighter {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {place : Usize} (read : s.nd.cache.val[place.val]? = some row) (wanted : row.want_ns ≠ .Nothing → row.address ≠ 0#u128)
    (run : discovery.Link.unsendable6 Mem s s.now place = ok s') : Lighter s s' := by
  obtain ⟨_, again, steps⟩ := unsendable6_pure (cachePure_of_stateInv inv) read
  obtain rfl := Library.ok_inj (run.symm.trans again)
  cases steps with
  | stays => exact .refl s
  | ends ends cache kept =>
    have held := wanted ends.1.wants
    have member := List.mem_of_getElem? read
    have fields := inv.cache_fields row member held
    have less := cacheSlotWeight_delete row held (live_of_want inv member held ends.1.wants)
      (fields.want_ns_sent ends.1.wants).2 fields.sent_le
    exact .of_row read cache (by omega) kept.mono (by rw [kept.owed_len])
      (knownNdCount_congr kept.owed kept.owed_start kept.owed_len).le

theorem row_timers_lighter {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {place : Usize} (inside : place.val < 8) (read : s.nd.cache.val[place.val]? = some row)
    (run : rowTimers s s.now place row = ok s') : Lighter s s' := by
  unfold rowTimers at run
  split at run
  · exact Library.ok_inj run ▸ .refl s
  rename_i held
  obtain ⟨s₁, first, run⟩ := Library.bind_ok_inv run
  split at first
  · rename_i out
    obtain ⟨_, _, _, timed⟩ := neighbour_timer_spec inv place inside row read held out.1 (fun _ => out.2)
    obtain rfl := Library.ok_inj (first.symm.trans timed.run)
    obtain ⟨new, there, named⟩ := neighbour_timer_row inv.cache_nodup read held first
    refine (neighbour_timer_lighter inv read held out.1 first).trans
      (unsendable6_lighter timed.inv there ?_ (timed.now_eq ▸ run))
    rcases named with same | rfl
    · exact fun _ => same ▸ held
    · simp [no_neighbour6_eq]
  · obtain rfl := Library.ok_inj first
    exact unsendable6_lighter inv read (fun _ => held) run

/-- The pass over the Neighbor Cache: steps nobody sees, what each row is after it, and a lower rank. -/
theorem timers_loop1_rank {c : _root_.Link.Calls.Config} (k : Nat) {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (place : Usize) (left : 8 - place.val = k) :
    ∃ s' es q', TimersLoop1SpecPost c s q place s' es q' ∧ CachePass s s' place.val 8 ∧ Lighter s s' := by
  obtain ⟨s', es, q', timed⟩ := timers_loop1_spec k inv place left
  obtain ⟨_, run, pass⟩ := timers_loop1_pass k (cachePure_of_stateInv inv) place left
  obtain rfl : _ = s' := congrArg linkOfFields (Library.ok_inj (run.symm.trans timed.run))
  refine ⟨_, es, q', timed, pass, ?_⟩
  replace run := timed.run
  clear timed pass
  induction k generalizing s q place with
  | zero =>
    rw [timers_loop1_end (by omega)] at run
    exact congrArg linkOfFields (Library.ok_inj run) ▸ .refl s
  | succ k ih =>
    have inside : place.val < 8 := by omega
    have read := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by simpa using inside)
    obtain ⟨s₁, _, _, first, timed⟩ := row_timers_spec inv inside read
    obtain ⟨next, -, after⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have after : next.val = place.val + 1 := by simpa using after
    rw [timers_loop1_next inside read first after, ← timed.now_eq] at run
    exact (row_timers_lighter inv inside read first).trans (ih timed.inv next (by omega) run)

end LinkLayerWakeProgress

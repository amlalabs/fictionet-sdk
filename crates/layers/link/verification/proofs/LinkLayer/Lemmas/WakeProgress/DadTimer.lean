import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Rank
import Library
import LinkLayer.Effect.Constants

/-! # Progress rank, quiet non-overdue, and wake-step progress for a host's link

This file: `dad_timer_rank_post`, `timers_loop0_rank_post`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `dad_timer_rank_post` gives about `s'`, `es`, `q'`. -/
structure DadTimerRankPostPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (at' : Usize) (o : nd.Own) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.dad_timer lm.mem s s.now at' = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  own_other : (∀ j < s.nd.own_len.val, j ≠ at'.val → s'.nd.own.val[j]? = s.nd.own.val[j]?)
  rank_eq : (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own)
  inv : StateInv c s' q'

/-- `coreWakeRank` decreases strictly when `dad_timer` transitions a tentative address to `.Assigned`. -/
theorem dad_timer_rank_post {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative) :
    ∃ s' es q', DadTimerRankPostPost c s q at' o s' es q' := by
  obtain ⟨s', es, q', dad_timer_post⟩ :=
    dad_timer_spec inv at' hat o ho hst
  have hdad := dad_timer_post.run
  have hruns := dad_timer_post.runs
  have hsil := dad_timer_post.silent
  have hs'_eq := dad_timer_post.frame
  have hother := dad_timer_post.own_other
  have inv' := dad_timer_post.inv
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hown4' : s'.nd.own.val.length = 4 := s'.nd.own.property
  have hlen_le := inv.own_len_le
  have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4]; omega
  have htake_len' : (s'.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4']; omega
  have ho_take : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
    have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
    rw [List.getElem?_take_of_lt hat, ho] at h
    exact Option.some.inj h.symm
  obtain ⟨o', ho'⟩ : ∃ o', s'.nd.own.val[at'.val]? = some o' :=
    ⟨s'.nd.own.val[at'.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have htake_set : s'.nd.own.val.take s.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set at'.val o' := by
    apply List.ext_getElem
    · simp [htake_len, htake_len']
    · intro j hj1 hj2
      have hj_lt : j < s.nd.own_len.val := by omega
      by_cases hja : j = at'.val
      · subst hja
        rw [List.getElem_set_self]
        have h := List.getElem?_eq_getElem hj1
        rw [List.getElem?_take_of_lt hat, ho'] at h
        exact Option.some.inj h.symm
      · rw [List.getElem_set_ne (Ne.symm hja)]
        have h1 := List.getElem?_eq_getElem hj1
        have h2 := List.getElem?_eq_getElem (by omega : j < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hj_lt, hother j hj_lt hja] at h1
        rw [List.getElem?_take_of_lt hj_lt] at h2
        exact Option.some.inj (h1.symm.trans h2)
  have hdad_cases :
      ((o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∧
        o'.state = .Assigned ∧ s.owed_up_len.val ≤ s'.owed_up_len.val) ∨
      (¬ (o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∧
        s' = s) := by
    have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
      rw [inv.dad_one]; decide
    obtain ⟨v, hv_exec, ready⟩ := LinkNdHostRfc.dad_done_once s.nd.retrans_ms o.last s.now o.dad
    cases (LinkEffect.dad_timer_effect ho).mp hdad with
    | waits goes_on test =>
      rw [htr, hv_exec] at test
      exact .inr ⟨fun over => goes_on ((Library.ok_inj test).symm.trans (ready.mpr over)), rfl⟩
    | ends test owe =>
      rw [htr, hv_exec] at test
      obtain ⟨_, after, post⟩ := owe_up_any_spec (LinkEffect.assignOwn s at' o) (.Address (.Assigned o.address))
        inv.owed_up_start_lt inv.owed_up_len_le inv.notice_places.room.notices
      obtain ⟨-, same⟩ := Prod.mk.inj (Library.ok_inj (owe.symm.trans post.run))
      subst same
      refine .inl ⟨ready.mp (Library.ok_inj test), ?_, post.owed_up_len_le⟩
      have row : s'.nd.own = s.nd.own.set at' (LinkEffect.assignedRow o) := by rw [post.frame]; rfl
      rw [row, Array.set_val_eq, List.getElem?_set_self (by omega), Option.some.injEq] at ho'
      rw [← ho']; rfl
  have hup_le : s.owed_up_len.val ≤ s'.owed_up_len.val := by
    rcases hdad_cases with ⟨-, -, hulen⟩ | ⟨-, rfl⟩ <;> omega
  have hcore_eq :
      coreWakeRank s' + (if isTentative o then 10 else 0) =
      coreWakeRank s + (if isTentative o' then 10 else 0) := by
    have hcnt := countP_set isTentative (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
    rw [ho_take] at hcnt
    have hcore_s' : coreWakeRank s' =
        (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
        10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((s'.nd.own.val.take s.nd.own_len.val).countP isTentative) +
        (s.nd.cache.val.map cacheSlotWeight).sum +
        100 * knownNdCount s := by
      unfold coreWakeRank knownNdCount
      conv_lhs => rw [hs'_eq]
    rw [hcore_s', htake_set]
    unfold coreWakeRank
    cases ho_st : o.state <;> cases ho'_st : o'.state <;> simp [isTentative, ho_st, ho'_st] at hcnt ⊢ <;> omega
  have hcore_le : coreWakeRank s' ≤ coreWakeRank s := by
    cases ho'_st : o'.state <;> simp [isTentative, hst, ho'_st] at hcore_eq <;> omega
  refine ⟨s', es, q', hdad, hruns, silent_of_quiet hsil, hs'_eq, hup_le, hcore_le, hother, fun hceq => ?_, inv'⟩
  rcases hdad_cases with ⟨-, ho'_ass, -⟩ | ⟨-, hs'_s⟩
  · simp [isTentative, hst, ho'_ass] at hcore_eq; omega
  · rw [hs'_s]

/-- What `timers_loop0_rank_post` gives about `s'`, `es`, `q'`. -/
structure TimersLoop0RankPostPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (at' : Usize) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop0 lm.mem s s.now at' = ok
      (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
       s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len,
       s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
       s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
       s'.nd.link_mtu, s'.nd.dad_transmits,
       s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
       s'.nd.generation, s'.nd.router_told, s'.nd.router_next, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
       s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
       s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
       s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral)
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  rank_eq : (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own)
  inv : StateInv c s' q'

/-- The rank after `discovery.Link.timers_loop0`. -/
theorem timers_loop0_rank_post {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : lm.State} {q : _root_.Link.Calls.State} (_inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ s' es q', TimersLoop0RankPostPost c s q at' s' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ => rfl, inv⟩
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv at' hle hdiff
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    have hstep1 : ∃ s1 es1 q1,
        (do
          let b ← match o.state with | .Tentative => ok true | .Assigned => ok false | .Duplicate => ok false
          if b && (o.deadline <= s.now) then discovery.Link.dad_timer lm.mem s s.now at' else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len, due := s1.due } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        coreWakeRank s1 ≤ coreWakeRank s ∧
        (coreWakeRank s1 = coreWakeRank s → s1.nd.own = s.nd.own) ∧
        StateInv c s1 q1 := by
      cases hst : o.state with
      | Tentative =>
        by_cases hdl : o.deadline ≤ s.now
        · obtain ⟨s1, es1, q1, dad_timer_rank_post_post⟩ :=
            dad_timer_rank_post inv at' hlt_nat o ho_get hst
          have hdad := dad_timer_rank_post_post.run
          have hr1 := dad_timer_rank_post_post.runs
          have hs1 := dad_timer_rank_post_post.silent
          have h1eq := dad_timer_rank_post_post.frame
          have hup1 := dad_timer_rank_post_post.owed_up_len_le
          have hcore1 := dad_timer_rank_post_post.rank_le
          have hceq1 := dad_timer_rank_post_post.rank_eq
          have hinv1 := dad_timer_rank_post_post.inv
          refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hup1, hcore1, hceq1, hinv1⟩
          have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, ↓reduceIte, hdad]
        · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ => rfl, inv⟩
          have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, Bool.false_eq_true, ↓reduceIte]
      | Assigned | Duplicate =>
        exact ⟨s, [], q, by simp [Std.bind_ok], .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ => rfl, inv⟩
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hup1, hcore1, hceq1, hinv1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hup2, hcore2, hceq2, hinv'⟩ :=
      ih hinv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, LinkLayerState.runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, by omega,
      fun hceq => (hceq2 (by omega)).trans (hceq1 (by omega)), hinv'⟩
    · rw [discovery.Link.timers_loop0, ite_eq_left hlt]
      simp only [link_places, Std.bind_ok, ho]
      cases hst : o.state <;> simp only [hst, Std.bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
      · by_cases hdl : o.deadline ≤ s.now
        · have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [hd_dl, ↓reduceIte] at hs1_exec ⊢
          rw [hs1_exec, Std.bind_ok, hat1, Std.bind_ok, ← hs1_now]; exact hloop2
        · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          simp only [hd_dl, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
          rw [ok.injEq] at hs1_exec; subst hs1_exec
          rw [Std.bind_ok, hat1, Std.bind_ok]; exact hloop2
      · rw [ok.injEq] at hs1_exec; subst hs1_exec; rw [hat1, Std.bind_ok]; exact hloop2
      · rw [ok.injEq] at hs1_exec; subst hs1_exec; rw [hat1, Std.bind_ok]; exact hloop2

end LinkLayerWakeProgress

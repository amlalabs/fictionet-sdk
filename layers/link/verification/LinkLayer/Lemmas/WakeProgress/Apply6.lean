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

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `dad_timer_rank_post`, `timers_loop0_rank_post`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- What `dad_timer_rank_post` gives about `s'`, `es`, `q'`. -/
structure DadTimerRankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (at' : Usize) (o : nd.Own) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.dad_timer Mem s s.now at' = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  own_other : (∀ j < s.nd.own_len.val, j ≠ at'.val → s'.nd.own.val[j]? = s.nd.own.val[j]?)
  own_post : (∀ o', s'.nd.own.val[at'.val]? = some o' →
      o'.state = .Tentative →
      o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val)
  rank_step : (o.dad.sent.val = 1 → o.last.val + s.nd.retrans_ms.val ≤ s.now.val →
      coreWakeRank s' + 10 = coreWakeRank s)
  rank_eq : (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own)
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- `coreWakeRank` decreases strictly when `dad_timer` transitions a tentative address to `.Assigned`. -/
theorem dad_timer_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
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
  have hpost := dad_timer_post.own_post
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
        o'.state = .Assigned ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        (s'.owed_up_len.val ≤ 16 ∨ s'.owed_up_len = s.owed_up_len)) ∨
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
        inv.owed_up_start_lt inv.owed_up_len_le (Nat.le_trans inv.upward_notices_le (by decide))
      obtain ⟨-, same⟩ := Prod.mk.inj (Library.ok_inj (owe.symm.trans post.run))
      subst same
      have width := congrArg List.length post.ring
      rw [show (LinkEffect.assignOwn s at' o).owed_up_len = s.owed_up_len from rfl,
        show (LinkEffect.assignOwn s at' o).upward_notices = s.upward_notices from rfl] at width
      have ordinary : s'.owed_up_len.val ≤ 16 ∨ s'.owed_up_len = s.owed_up_len := by
        have most := inv.upward_notices_le
        by_cases room : s.owed_up_len.val < s.upward_notices.val
        · left
          simp [ringElems, _root_.Link.Calls.pushOwedUp, Nat.not_le.mpr room] at width
          omega
        · right
          apply UScalar.eq_of_val_eq
          simpa [ringElems, _root_.Link.Calls.pushOwedUp, Nat.le_of_not_gt room] using width
      refine .inl ⟨ready.mp (Library.ok_inj test), ?_, post.owed_up_len_le, ordinary⟩
      have row : s'.nd.own = s.nd.own.set at' (LinkEffect.assignedRow o) := by rw [post.frame]; rfl
      rw [row, Array.set_val_eq, List.getElem?_set_self (by omega), Option.some.injEq] at ho'
      rw [← ho']; rfl
  have hup_le : s.owed_up_len.val ≤ s'.owed_up_len.val := by
    rcases hdad_cases with ⟨-, -, hulen, _⟩ | ⟨-, rfl⟩ <;> omega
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
  refine ⟨s', es, q', hdad, hruns, hsil, hs'_eq, hup_le, hcore_le, hother, hpost, ?_, ?_, inv', ?_⟩
  · intro hs1 hle
    rcases hdad_cases with ⟨-, ho'_ass, -, -⟩ | ⟨hnot, -⟩
    · simp [isTentative, hst, ho'_ass] at hcore_eq
      omega
    · exact absurd ⟨hs1, hle⟩ hnot
  · intro hceq
    rcases hdad_cases with ⟨-, ho'_ass, -, -⟩ | ⟨-, hs'_s⟩
    · simp [isTentative, hst, ho'_ass] at hcore_eq; omega
    · rw [hs'_s]

  · intro cap
    rcases hdad_cases with ⟨_, _, _, ordinary | same⟩ | ⟨_, rfl⟩
    · exact resolution_capacity_of_ordinary_length s' ordinary
    · exact cap.frame (by rw [hs'_eq]) (by rw [hs'_eq]) (by rw [same])
    · exact cap

/-- What `timers_loop0_rank_post` gives about `s'`, `es`, `q'`. -/
structure TimersLoop0RankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (at' : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop0 Mem s s.now at' = ok
      (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
       s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd.own, s'.nd.own_len,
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
  own_before : (∀ j < at'.val, s'.nd.own.val[j]? = s.nd.own.val[j]?)
  own_post : (∀ j, at'.val ≤ j → j < s.nd.own_len.val → ∀ o', s'.nd.own.val[j]? = some o' →
      o'.state = .Tentative →
      o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val)
  rank_step : ((∃ j, at'.val ≤ j ∧ j < s.nd.own_len.val ∧ ∃ o, s.nd.own.val[j]? = some o ∧
        o.state = .Tentative ∧ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) →
      coreWakeRank s' < coreWakeRank s)
  rank_eq : (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own)
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Loop rank & quiescence postcondition for `discovery.Link.timers_loop0`. -/
theorem timers_loop0_rank_post {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (_inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ s' es q', TimersLoop0RankPostPost c s q at' s' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ _ => rfl,
      fun j h1 h2 => by omega, fun ⟨j, h1, h2, _⟩ => by omega, fun _ => rfl, inv, id⟩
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
          if b && (o.deadline <= s.now) then discovery.Link.dad_timer Mem s s.now at' else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len, due := s1.due } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        coreWakeRank s1 ≤ coreWakeRank s ∧
        (∀ j < s.nd.own_len.val, j ≠ at'.val → s1.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        (∀ o', s1.nd.own.val[at'.val]? = some o' → o'.state = .Tentative →
          o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val) ∧
        (o.state = .Tentative → o.dad.sent.val = 1 → o.last.val + s.nd.retrans_ms.val ≤ s.now.val →
          coreWakeRank s1 < coreWakeRank s) ∧
        (coreWakeRank s1 = coreWakeRank s → s1.nd.own = s.nd.own) ∧
        StateInv c s1 q1 ∧ (ResolutionCapacity s → ResolutionCapacity s1) := by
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
          have hoth1 := dad_timer_rank_post_post.own_other
          have hpost1 := dad_timer_rank_post_post.own_post
          have hstr1 := dad_timer_rank_post_post.rank_step
          have hceq1 := dad_timer_rank_post_post.rank_eq
          have hinv1 := dad_timer_rank_post_post.inv
          have cap1 := dad_timer_rank_post_post.capacity
          refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hup1, hcore1, hoth1,
            fun o' ho' ht' => hpost1 o' ho' ht',
            fun _ hs1v hle_t => by have := hstr1 hs1v hle_t; omega, hceq1, hinv1, cap1⟩
          have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, ↓reduceIte, hdad]
        · have hnow_lt_dl : s.now.val < o.deadline.val := by scalar_tac
          have h_dad := inv.own_dad_inv at'.val hlt_nat o ho_get hst
          have hsent_le := h_dad.sent_le
          have hsent1 := h_dad.sent_once
          refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv, id⟩
          · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
            simp only [Std.bind_ok, Bool.true_and, hd_dl, Bool.false_eq_true, ↓reduceIte]
          · intro o' ho' _
            rw [ho_get, Option.some.injEq] at ho'; subst ho'
            by_cases hs0 : o.dad.sent.val = 0
            · exact Or.inl hs0
            · right
              have hdl1 := (hsent1 (by omega)).2.2
              have hact : activeAt (o.last.val + s.nd.retrans_ms.val) ≤ o.last.val + s.nd.retrans_ms.val :=
                Nat.min_le_left _ _
              omega
          · intro _ hs1v hle_t
            exfalso
            have hdl1 := (hsent1 hs1v).2.2
            have hact : activeAt (o.last.val + s.nd.retrans_ms.val) ≤ o.last.val + s.nd.retrans_ms.val :=
              Nat.min_le_left _ _
            omega
      | Assigned | Duplicate =>
        refine ⟨s, [], q, by simp [Std.bind_ok], .nil rfl, by simp, rfl, le_refl _, le_refl _,
          fun _ _ _ => rfl, ?_, (fun h => by cases h), fun _ => rfl, inv, id⟩
        intro o' ho' ht'; rw [ho_get, Option.some.injEq] at ho'; subst ho'; rw [hst] at ht'; cases ht'
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hup1, hcore1, hoth1, hpost1, hstr1, hceq1, hinv1, cap1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hup2, hcore2, hpre2, hpost2, hstr2, hceq2, hinv', cap2⟩ :=
      ih hinv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, LinkLayerState.runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, by omega, ?_, ?_, ?_,
      fun hceq => (hceq2 (by omega)).trans (hceq1 (by omega)), hinv', fun cap => cap2 (cap1 cap)⟩
    · rw [discovery.Link.timers_loop0, ite_eq_left hlt]
      simp only [array_as_ref_eq, Std.bind_ok, ho]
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
    · intro j hj
      rw [hpre2 j (by omega), hoth1 j (by omega) (by omega)]
    · intro j hj1 hj2 o' ho' ht'
      by_cases hja : j = at'.val
      · subst hja
        rw [hpre2 at'.val (by omega)] at ho'
        exact hpost1 o' ho' ht'
      · rw [← hs1_now, ← hs1_ret]
        exact hpost2 j (by omega) (by rw [hs1_len]; exact hj2) o' ho' ht'
    · rintro ⟨j, hj1, hj2, oj, hoj, hstj, hs1j, hlej⟩
      by_cases hja : j = at'.val
      · subst hja
        rw [ho_get, Option.some.injEq] at hoj; subst hoj
        have := hstr1 hstj hs1j hlej
        omega
      · have hoj1 : s1.nd.own.val[j]? = some oj := by rw [hoth1 j hj2 hja]; exact hoj
        have := hstr2 ⟨j, by omega, by rw [hs1_len]; exact hj2, oj, hoj1, hstj, hs1j, by rw [hs1_now, hs1_ret]; exact hlej⟩
        omega

def CooldownFuture (s : ArrayLink) : Prop :=
  ∀ row ∈ s.nd.cache.val, row.address ≠ 0#u128 → row.failed = true →
    s.now.val < U64.max / 2 → s.now.val < row.deadline.val

theorem cooldownFuture_of_due_future {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (future : s.now.val < s.due.val) : CooldownFuture s := by
  intro row member nonzero _ _
  exact Nat.lt_of_lt_of_le future (inv.due_bound.2.2.1 row member nonzero).1

end LinkLayerWakeProgress

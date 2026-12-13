import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.NeighbourTimerRank

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `timers_loop1_rank_post`. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- Loop rank & quiescence postcondition for `discovery.Link.timers_loop1`. -/
theorem timers_loop1_rank_post {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (_inv : StateInv c s q) (place : Usize),
      place.val ≤ 8 → 8 - place.val = k →
      s.due.val ≤ s.now.val →
      ∃ s' es q', TimersLoop1RankPostPost c s q place s' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv place hpl hdiff _
    have hge : ¬ (place < 8#usize) := fun h => by have : place.val < 8 := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
      fun _ _ => rfl, fun j h1 h2 => by omega, fun _ ⟨j, h1, h2, _⟩ => by omega, fun _ => rfl, inv, fun j lower upper => by omega, id,
      fun j lower upper => by omega⟩
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv place hpl hdiff hdue_le
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have hn_el : s.nd.cache.val[place.val]'(by omega) = n := by
      have h := List.getElem?_eq_getElem (by omega : place.val < s.nd.cache.val.length)
      rw [hn_get] at h; exact Option.some.inj h.symm
    obtain ⟨asrc, hasrc, -, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
      (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
    have hbody : ∃ s1 es1 q1,
        (if n.address != 0#u128 then do
            let (s1_, b) ← match n.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i1 ← nd.Nd.assigned_source Mem s.nd
            if (¬ b) && (i1 = 0#u128) then do
              let (s2, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
              let (entry, index_mut_back) ← Slice.index_mut_usize s2 place
              let i2 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
              let b1 ← match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true
              let (i3, back) ← if b1 then do let i4 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms); let i5 ← discovery.active_at i4; ok (i5, fun s3 => s3)
                else ok (entry.deadline, fun s3 => s3)
              let s3 := index_mut_back { entry with since := s.now, deadline := i3, sent := i2, want_ns := nd.Solicit.Nothing }
              let s4 := back s3
              let t := as_mut_back s4
              ok { s with nd := { s.nd with cache := t } }
            else
              let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              if b1 && (n.deadline <= s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ } else ok s
          else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with
            cache := s1.nd.cache, routers := s1.nd.routers, dests := s1.nd.dests,
            generation := s1.nd.generation, ns_unheld := s1.nd.ns_unheld,
            router_told := s1.nd.router_told, router_next := s1.nd.router_next }
          owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len
          due := s1.due } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        s1.owed_len.val ≤ s.owed_len.val ∧
        s1.due.val ≤ s.due.val ∧
        coreWakeRank s1 ≤ coreWakeRank s ∧
        (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ n', s1.nd.cache.val[place.val]? = some n' → n'.address ≠ 0#u128 →
          (s1.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n'.failed = false →
          (n'.entry.reach = .Reachable → s.now.val < n'.since.val + s.nd.reachable_ms.val) ∧
          (n'.entry.reach = .Delay → s.now.val < n'.since.val + 5000) ∧
          ((n'.entry.reach = .Incomplete ∨ n'.entry.reach = .Probe) → n'.want_ns = .Nothing →
            s.now.val < n'.since.val + s.nd.retrans_ms.val) ∧
          (n'.want_ns ≠ .Nothing → asrc ≠ 0#u128)) ∧
        (n.address ≠ 0#u128 → s1.owed_up_len.val = 0 → n.failed = false →
          ((n.want_ns = .Nothing ∧
            ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
             (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
             ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
           (n.want_ns ≠ .Nothing ∧ asrc = 0#u128)) →
          coreWakeRank s1 < coreWakeRank s) ∧
        (coreWakeRank s1 = coreWakeRank s → s1 = s) ∧
        StateInv c s1 q1 ∧ FutureFailedAt s1 place.val s.now.val ∧
        (ResolutionCapacity s → ResolutionCapacity s1) ∧
        (∀ a b, s.nd.cache.val[place.val]? = some a → s1.nd.cache.val[place.val]? = some b →
          cacheSlotWeight b ≤ cacheSlotWeight a) := by
      by_cases hnz : n.address = 0#u128
      · refine ⟨s, [], q, by simp [hnz], .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
          fun _ _ _ => rfl, ?_, fun h => absurd hnz h, fun _ => rfl, inv, ?_, id,
          fun a b ha hb => by rw [ha, Option.some.injEq] at hb; subst hb; exact le_refl _⟩
        · intro n' hn' hnz'; rw [hn_get, Option.some.injEq] at hn'; subst hn'; exact absurd hnz hnz'
        · intro row hrow nonzero _ _
          rw [hn_get, Option.some.injEq] at hrow
          subst row
          exact (nonzero hnz).elim
      · have hnz_b : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        have hcf := inv.cache_fields n (List.mem_of_getElem? hn_get) hnz
        cases hwn : n.want_ns with
        | Nothing =>
          have hrec_n : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp at hwn; subst hwn; rfl
          have hd_nt : decide (¬ true = true) = false := by decide
          have hd_nT : decide (¬ True) = false := by decide
          by_cases hdl : n.deadline ≤ s.now
          · have hd_dl : decide (n.deadline ≤ s.now) = true := decide_eq_true hdl
            obtain ⟨s1, es1, q1, neighbour_timer_rank_post_post⟩ :=
              neighbour_timer_rank_post inv place hpl8 n hn_get hnz hwn (fun _ => hdl)
            have hnt := neighbour_timer_rank_post_post.run
            have hr1 := neighbour_timer_rank_post_post.runs
            have hs1 := neighbour_timer_rank_post_post.silent
            have h1eq := neighbour_timer_rank_post_post.frame
            have hup1 := neighbour_timer_rank_post_post.owed_up_len_le
            have hol1 := neighbour_timer_rank_post_post.owed_len_le
            have hcore1 := neighbour_timer_rank_post_post.rank_le
            have hoth1 := neighbour_timer_rank_post_post.others_kept
            have hpost1 := neighbour_timer_rank_post_post.cache_post
            have hstr1 := neighbour_timer_rank_post_post.rank_step
            have hrtr1 := neighbour_timer_rank_post_post.rank_eq
            have hinv1 := neighbour_timer_rank_post_post.inv
            have cooldown1 := neighbour_timer_rank_post_post.cooldown
            have cap1 := neighbour_timer_rank_post_post.capacity
            have hdue1 : s1.due.val ≤ s.due.val := by
              obtain ⟨s1', _, _, neighbour_timer_post⟩ := neighbour_timer_spec inv place hpl8 n hn_get hnz hwn (fun _ => hdl)
              have hnt' := neighbour_timer_post.run
              have hd1 := neighbour_timer_post.due_le
              rw [hnt, ok.injEq] at hnt'; subst hnt'; exact hd1
            refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hup1, hol1, hdue1, hcore1, hoth1, ?_, ?_, hrtr1, hinv1, cooldown1, cap1,
              fun a b ha hb => by
                rw [hn_get, Option.some.injEq] at ha; subst ha
                exact neighbour_timer_rank_post_post.row_le b hb⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nT, Bool.false_and,
                Bool.false_eq_true, Bool.true_and, hd_dl, hrec_n, hnt]
            · intro n' hn' hnz' allowed live
              obtain ⟨p1, p2, p3, p4⟩ := hpost1 n' hn' hnz' allowed live
              refine ⟨p1, p2, p3, fun hwn' => ?_⟩
              obtain ⟨asrc', hasrc', hne'⟩ := p4 hwn'
              rw [hasrc, ok.injEq] at hasrc'; subst hasrc'; exact hne'
            · rintro _ empty _ (⟨-, hcond⟩ | ⟨hwn', -⟩)
              · exact hstr1 empty hcond
              · exact absurd rfl hwn'
          · have hd_dl : decide (n.deadline ≤ s.now) = false := decide_eq_false hdl
            have hnow_lt_dl : s.now.val < n.deadline.val := by scalar_tac
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
              fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv, ?_, id,
              fun a b ha hb => by rw [ha, Option.some.injEq] at hb; subst hb; exact le_refl _⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nT, Bool.false_and,
                Bool.false_eq_true, Bool.true_and, hd_dl]
            · intro n' hn' _ _ live
              rw [hn_get, Option.some.injEq] at hn'; subst hn'
              have hdl_eq := hcf.deadline_eq live
              refine ⟨fun hr => ?_, fun hr => ?_, fun hr _ => ?_, fun hw => absurd hwn hw⟩
              · simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.reachable_ms.val) (U64.max - 1); omega
              · simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + 5000) (U64.max - 1); omega
              · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq <;>
                  have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1) <;> omega
            · intro _ _ live
              have hdl_eq := hcf.deadline_eq live
              rintro (⟨-, ⟨hr, hle⟩ | ⟨hr, hle⟩ | ⟨hr | hr, hle⟩⟩ | ⟨hwn', -⟩)
              · exfalso; simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.reachable_ms.val) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + 5000) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1); omega
              · exact absurd rfl hwn'
            · intro row hrow _ _ _
              rw [hn_get, Option.some.injEq] at hrow
              subst row
              exact hnow_lt_dl
        | Multicast | Unicast =>
          have hwn_nz : n.want_ns ≠ .Nothing := by simp [hwn]
          have hd_nf : decide (¬ false = true) = true := by decide
          have hd_nF : decide (¬ False) = true := by decide
          by_cases has0 : asrc = 0#u128
          · have hno_ass : ¬ ∃ a, q.nd.assigned a = true := by
              rintro ⟨a, ha⟩
              unfold _root_.Link.Calls.NdState.assigned at ha
              rw [inv.own_eq, List.any_eq_true] at ha
              obtain ⟨x, hx, hxp⟩ := ha
              obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
              cases hst : o.state <;> simp [hst] at hfm
              · subst hfm; simp at hxp
              · exact hasrc_z has0 o ho hst
            obtain ⟨dl1, s1, es1, q1, hdl1, hs1_def, hr1, hs1, hinv1⟩ :=
              LinkLayerNdCore.timers_loop1_ns_unsendable inv hdue_le place hpl8 n hn_get hnz hwn_nz hno_ass
            obtain ⟨⟨en0, hb0⟩, hm0, hen0v, hb0v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
            have hen0_eq : en0 = n := by
              have h := List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8 : place.val < s.nd.cache.val.length)
              rw [hn_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
            have hreach_ip := (hcf.want_ns_sent hwn_nz).2
            have hsent_lt3 := (hcf.want_ns_sent hwn_nz).1
            have hd_as0 : decide (asrc = 0#u128) = true := decide_eq_true has0
            let n_new : nd.Neighbour6 :=
              { n with since := s.now, deadline := dl1, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
            have hs1_cval : s1.nd.cache.val = s.nd.cache.val.set place.val n_new := by
              rw [hs1_def]
              have hb : (s.nd.cache.to_slice.set place n_new).val = s.nd.cache.val.set place.val n_new := by
                rw [slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.nd.cache _ (by rw [hb, List.length_set, hcache8]; rfl)).trans hb
            have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val n_new (by omega)
            rw [hn_el] at hsum
            have hsent_val : n_new.sent.val = n.sent.val + 1 := by
              dsimp only [n_new]; exact u8_sat_add_1 n.sent (by omega)
            have hw_lt : cacheSlotWeight n_new + 2 ≤ cacheSlotWeight n := by
              have live := live_of_want inv (List.mem_of_getElem? hn_get) hnz (by simp [hwn])
              have h1 := cacheSlotWeight_sent_inc n n_new.sent hnz live hreach_ip (by omega) hsent_val
              have h2 : cacheSlotWeight n_new = cacheSlotWeight { n with sent := n_new.sent, want_ns := .Nothing } := by
                unfold cacheSlotWeight; rfl
              omega
            have hcore_lt : coreWakeRank s1 < coreWakeRank s := by
              have hcore_s1 : coreWakeRank s1 =
                  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
                  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
                  10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
                  ((s.nd.cache.val.set place.val n_new).map cacheSlotWeight).sum +
                  100 * knownNdCount s := by
                have hkn1 : knownNdCount s1 = knownNdCount s := by rw [hs1_def]; rfl
                unfold coreWakeRank; rw [hkn1, hs1_cval]; conv_lhs => rw [hs1_def]
              rw [hcore_s1]; unfold coreWakeRank; omega
            refine ⟨s1, es1, q1, ?_, hr1, hs1, by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def],
              by omega, fun j hj hne => by rw [hs1_cval, List.getElem?_set_ne (Ne.symm hne)],
              ?_, fun _ _ _ _ => hcore_lt, fun h => by omega, hinv1, ?_, ?_,
              fun a b ha hb => by
                rw [hn_get, Option.some.injEq] at ha; subst ha
                rw [hs1_cval, List.getElem?_set_self (by omega), Option.some.injEq] at hb; subst hb
                omega⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_as0, Bool.true_and,
                array_as_mut_eq, hm0, lift]
              rcases hreach_ip with hrc | hrc <;>
                (simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1]; rw [hs1_def, hen0_eq, hb0v])
            · intro n' hn' _ _ _
              rw [hs1_cval, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
              have hret_pos := inv.retrans_bounds.1
              refine ⟨fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun _ _ => (by dsimp only [n_new]; omega),
                fun h => absurd rfl h⟩
            · apply futureFailedAt_unfailed (row := n_new)
              · rw [hs1_cval, List.getElem?_set_self (by omega)]
              · change n.failed = false
                exact live_of_want inv (List.mem_of_getElem? hn_get) hnz hwn_nz
            · intro cap
              apply cap.replace_nd hn_get (by rw [hs1_def]) hs1_cval
              have same : isPendingNd n_new = isPendingNd n := rfl
              rw [same, hs1_def]
          · have hd_as0 : decide (asrc = 0#u128) = false := decide_eq_false has0
            have hreach_ip := (hcf.want_ns_sent hwn_nz).2
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
              fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv,
              futureFailedAt_unfailed hn_get (live_of_want inv (List.mem_of_getElem? hn_get) hnz hwn_nz), id,
              fun a b ha hb => by rw [ha, Option.some.injEq] at hb; subst hb; exact le_refl _⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nF, hd_as0,
                Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            · intro n' hn' _ _ _
              rw [hn_get, Option.some.injEq] at hn'; subst hn'
              exact ⟨fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun _ h => (by simp [hwn] at h), fun _ => has0⟩
            · rintro _ _ _ (⟨h, -⟩ | ⟨-, h⟩)
              · cases h
              · exact absurd h has0
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hup1, hol1, hdue1, hcore1, hoth1, hpost1, hstr1, hrtr1, hinv1, hCool1, cap1, hrow1⟩ := hbody
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
    have hs1_asrc : nd.Nd.assigned_source Mem s1.nd = ok asrc := by
      have hown_eq : s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]; exact ⟨rfl, rfl⟩
      unfold nd.Nd.assigned_source at hasrc ⊢
      unfold nd.Nd.owned at hasrc ⊢
      rw [hown_eq.1, hown_eq.2]; exact hasrc
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hup2, hol2, hdue2, hcore2, hpre2, hpost2, hstr2, hrtr2, hinv', hCool2, cap2, hrows2⟩ :=
      ih hinv1 pl1 (by omega) (by omega) (by rw [hs1_now]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, LinkLayerState.runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, by omega, by omega, by omega, ?_, ?_, ?_,
      fun hceq => (hrtr2 (by omega)).trans (hrtr1 (by omega)), hinv', ?_, fun cap => cap2 (cap1 cap), ?_⟩
    · rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
      simp only [array_as_ref_eq, Std.bind_ok, hn]
      exact (congrArg (fun r => Std.bind r (fun self1 => do let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1)) hs1_exec).trans
        (by rw [Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop2)
    · intro j hj; rw [hpre2 j (by omega), hoth1 j (by omega) (by omega)]
    · intro j hj1 hj2 n' hn' hnz' allowed live
      by_cases hjp : j = place.val
      · subst hjp
        rw [hpre2 place.val (by omega)] at hn'
        obtain ⟨p1, p2, p3, p4⟩ := hpost1 n' hn' hnz' (allowed.imp (fun empty => by omega) id) live
        exact ⟨p1, p2, p3, fun hwn' => ⟨asrc, hasrc, p4 hwn'⟩⟩
      · obtain ⟨p1, p2, p3, p4⟩ := hpost2 j (by omega) hj2 n' hn' hnz' (allowed.imp id cap1) live
        rw [hs1_now, hs1_rch] at p1; rw [hs1_now] at p2; rw [hs1_now, hs1_ret] at p3
        refine ⟨p1, p2, p3, fun hwn' => ?_⟩
        obtain ⟨asrc', hasrc', hne'⟩ := p4 hwn'
        rw [hs1_asrc, ok.injEq] at hasrc'; subst hasrc'
        exact ⟨asrc, hasrc, hne'⟩
    · rintro empty ⟨j, hj1, hj2, nj, hnj, hnjz, live, hcond⟩
      by_cases hjp : j = place.val
      · subst hjp
        rw [hn_get, Option.some.injEq] at hnj; subst hnj
        have hcond' : (n.want_ns = .Nothing ∧
            ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
             (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
             ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
            (n.want_ns ≠ .Nothing ∧ asrc = 0#u128) := by
          rcases hcond with h1 | ⟨hwn', has0'⟩
          · exact Or.inl h1
          · rw [hasrc, ok.injEq] at has0'; exact Or.inr ⟨hwn', has0'⟩
        have := hstr1 hnjz (by omega) live hcond'
        omega
      · have hnj1 : s1.nd.cache.val[j]? = some nj := by rw [hoth1 j hj2 hjp]; exact hnj
        have hcond1 : (nj.want_ns = .Nothing ∧
            ((nj.entry.reach = .Reachable ∧ nj.since.val + s1.nd.reachable_ms.val ≤ s1.now.val) ∨
             (nj.entry.reach = .Delay ∧ nj.since.val + 5000 ≤ s1.now.val) ∨
             ((nj.entry.reach = .Incomplete ∨ nj.entry.reach = .Probe) ∧ nj.since.val + s1.nd.retrans_ms.val ≤ s1.now.val))) ∨
            (nj.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s1.nd = ok 0#u128) := by
          rw [hs1_now, hs1_rch, hs1_ret]
          rcases hcond with h1 | ⟨hwn', has0'⟩
          · exact Or.inl h1
          · rw [hasrc, ok.injEq] at has0'; exact Or.inr ⟨hwn', has0' ▸ hs1_asrc⟩
        have := hstr2 empty ⟨j, by omega, hj2, nj, hnj1, hnjz, live, hcond1⟩
        omega
    · intro j lower upper
      by_cases atPlace : j = place.val
      · subst j
        intro row present nonzero failed
        rw [hpre2 place.val (by omega)] at present
        exact hCool1 row present nonzero failed
      · rw [← hs1_now]
        exact hCool2 j (by omega) upper
    · intro j lower upper a b ha hb
      by_cases atPlace : j = place.val
      · subst j
        rw [hpre2 place.val (by omega)] at hb
        exact hrow1 a b ha hb
      · exact hrows2 j (by omega) upper a b (by rw [hoth1 j upper atPlace]; exact ha) hb

end LinkLayerWakeProgress

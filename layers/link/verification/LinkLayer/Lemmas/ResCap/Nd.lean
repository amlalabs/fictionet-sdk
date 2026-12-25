import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersLoop2
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Constants

/-! # Pure `ResolutionCapacity` Preservation Across Native `Link` Operations -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdWire LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerResCap

set_option hygiene false in
/-- Read the native stamp. It adds the resolution serial and otherwise keeps
the input to the final cache write. -/
local macro "read_finish_state" state:ident : tactic => `(tactic| (
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨serial, resolved⟩, allocation, h⟩ := result_bind_eq_ok h
  have allocationState := LinkEffect.resolution_for_state _ allocation
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨stamped, _, _, _⟩, stamp, h⟩ := result_bind_eq_ok h
  have state_eq : ∃ serial, stamped = { $state with resolution_serial := serial } := by
    split at stamp
    · obtain ⟨_, -, stamp⟩ := result_bind_eq_ok stamp
      obtain ⟨⟨next, deadline⟩, timer, stamp⟩ := result_bind_eq_ok stamp
      have same := congrArg Prod.fst (Library.ok_inj stamp)
      dsimp only at same
      rw [← same]
      cases reach <;> simp only [lift, Std.bind_ok] at timer
      all_goals first
        | exact ⟨_, (Prod.mk.inj (Library.ok_inj timer)).1.symm.trans allocationState⟩
        | obtain ⟨_, -, timer⟩ := result_bind_eq_ok timer
          exact ⟨_, (Prod.mk.inj (Library.ok_inj timer)).1.symm.trans allocationState⟩
    · exact ⟨_, (congrArg Prod.fst (Library.ok_inj stamp)).symm.trans allocationState⟩
  obtain ⟨_, rfl⟩ := state_eq))

/-- General capacity + `CacheNodup` preservation for `apply6` when `actions.queued ≠ .Unreachable`.
- Either every new `.Incomplete` entry already has a pending cache row for `addr` (capacity preserved directly),
- Or the call keeps the router set and there is space for one new pending ND row. -/
theorem apply6_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {conf : discovery.Confirmed}
    (hr : ResCapInv s)
    (hno_unreach : actions.queued ≠ .Unreachable)
    (hroom : (∀ en, after = some en → en.reach = .Incomplete →
        ∃ j < 8, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
      (actions.routers = .Keep ∧ s.owed_up_len.val + pendingArpCount s + pendingNdCount s < 32))
    (h : discovery.Link.apply6 Mem s now addr after actions conf = ok s') :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.apply6 at h
  obtain ⟨b_rm, hremove, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hs1_preserved : ResCapInv s1 ∧ s1.neighbours = s.neighbours ∧
      s1.nd.cache = s.nd.cache ∧ s1.owed_len = s.owed_len := by
    cases b_rm with
    | true =>
      simp only [↓reduceIte] at hs1
      obtain ⟨cap, arp, cache, owed, _⟩ := remove_router_preserves_resCapInv hs1 hr
      exact ⟨cap, arp, cache, owed⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1
      subst hs1
      exact ⟨hr, rfl, rfl, rfl⟩
  obtain ⟨hr1, arpAfterRouter, cacheAfterRouter, owedLenAfterRouter⟩ := hs1_preserved
  have hroom1 : (∀ en, after = some en → en.reach = .Incomplete →
      ∃ j < 8, ∃ nb, s1.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
    s1.owed_up_len.val + pendingArpCount s1 + pendingNdCount s1 < 32 := by
    rcases hroom with h1 | ⟨keep, room⟩
    · exact Or.inl (by rw [cacheAfterRouter]; exact h1)
    · rw [keep, ok.injEq] at hremove
      subst hremove
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1
      subst hs1
      exact Or.inr room
  cases hq : actions.queued with
  | Unreachable => exact absurd hq hno_unreach
  | Keep | Send =>
  simp only [hq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, place_post⟩ := place_spec s1.nd addr
  have hpl := place_post.run
  have hpl_le := place_post.idx_le
  have hpl_lt := place_post.found
  have hpl_ge := place_post.no_dup
  rw [hpl, Std.bind_ok] at h
  cases after with
  | none =>
    dsimp only at h
    rw [cache_len_eq, Std.bind_ok] at h
    by_cases hlt : pl < 8#usize
    · rw [ite_eq_left hlt] at h
      simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨ev, hev, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hread⟩ := slice_index_ok_bounds s1.nd.cache pl ev hev
      obtain ⟨s2, hne, h⟩ := result_bind_eq_ok h
      obtain ⟨noteArp, noteCache, noteUpLen, noteOwedLen⟩ := note_ns_evicted_fields hne
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨sl2, hsl2, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hc_val⟩ := slice_update_ok_bounds s2.nd.cache pl nd.NO_NEIGHBOUR6 sl2 hsl2
      rw [ok.injEq] at h; subst h
      have hc_val' : (arrayMutBack s2.nd.cache sl2).val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
        rw [hc_val, noteCache]
      refine ⟨⟨?_, cacheNodup_set_zero hr1.2.1 hc_val', by
          change s2.upward_notices.val ≤ 16
          rw [note_ns_evicted_spec, ok.injEq] at hne; rw [← hne]; exact hr1.2.2⟩,
        noteArp.trans arpAfterRouter,
        by change s2.owed_len.val ≤ s.owed_len.val; rw [noteOwedLen, owedLenAfterRouter]⟩
      apply hr1.1.replace_nd (after := { s2 with nd := { s2.nd with cache := arrayMutBack s2.nd.cache sl2 } }) hread noteArp hc_val'
      rw [noteUpLen]; simp [isPendingNd, LinkEffect.no_neighbour6_eq]
    · rw [ite_eq_right hlt, ok.injEq] at h; subst h
      exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
  | some en =>
    dsimp only at h
    rw [cache_len_eq, Std.bind_ok] at h
    by_cases hpl8 : pl = 8#usize
    · rw [ite_eq_left hpl8] at h
      obtain ⟨claim, -, h⟩ := result_bind_eq_ok h
      obtain ⟨v, victim_post⟩ := victim_spec s1.nd claim
      have hv := victim_post.run
      rw [hv, Std.bind_ok] at h
      by_cases hv8 : v = 8#usize
      · rw [ite_eq_left hv8, ok.injEq] at h; subst h
        exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
      · rw [ite_eq_right hv8] at h
        simp only [array_as_ref_eq, Std.bind_ok] at h
        obtain ⟨ev, hev, h⟩ := result_bind_eq_ok h
        obtain ⟨hvlt, hread_v⟩ := slice_index_ok_bounds s1.nd.cache v ev hev
        have hfin_fresh : ∀ (s3 : ArrayLink) (p_in : nd.Neighbour6),
            discovery.Link.finish_apply6 Mem s3 now v p_in = ok s' →
            s3.neighbours = s1.neighbours →
            s3.nd.cache = s1.nd.cache →
            s3.owed_len = s1.owed_len →
            s3.upward_notices = s1.upward_notices →
            s3.owed_up_len.val = s1.owed_up_len.val +
              (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) →
            p_in.address = addr →
            p_in.entry = en →
            p_in.failed = false →
            ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.owed_len.val ≤ s.owed_len.val := by
          intro s3 p_in htail hs3_n hs3_c hs3_ow hs3_un hs3_up hp_a hp_e hp_f
          obtain ⟨hs'n, hs'up, hs'ow, hv8lt, ⟨p', hc_val, hp'_a, hp'_e, hp'_f⟩, hs'unot⟩ := finish_apply6_cache_update htail
          rw [hp_a] at hp'_a; rw [hp_e] at hp'_e; rw [hp_f] at hp'_f
          have hc_val' : s'.nd.cache.val = s1.nd.cache.val.set v.val p' := by rw [hc_val, hs3_c]
          have hnodup'' : CacheNodup s' := by
            by_cases hnz : addr = 0#u128
            · intro i j hi hj hne_ij a b ha hb haz hbz
              rw [hc_val'] at ha hb
              by_cases hi' : i = v.val
              · subst hi'; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hi), Option.some.injEq] at ha
                subst ha; exact absurd (hp'_a.trans hnz) haz
              · by_cases hj' : j = v.val
                · subst hj'; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hj), Option.some.injEq] at hb
                  subst hb; exact absurd (hp'_a.trans hnz) hbz
                · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
                  rw [List.getElem?_set_ne (Ne.symm hj')] at hb
                  exact hr1.2.1 i j hi hj hne_ij a b ha hb haz hbz
            · exact cacheNodup_set_fresh hr1.2.1 hc_val' (fun k hk8 _ nb hnb => hp'_a ▸ hpl_ge hnz k (by rw [hpl8]; exact hk8) nb hnb)
          have hcap' : ResolutionCapacity s' := by
            by_cases hinc : en.reach = .Incomplete
            · rcases hroom1 with h1 | h2
              · obtain ⟨j, hj, nb, hnb_r, hnb_p, hnb_a⟩ := h1 en rfl hinc
                have hnz : addr ≠ 0#u128 := by
                  unfold isPendingNd at hnb_p; simp only [Bool.and_eq_true, bne_iff_ne] at hnb_p
                  rw [← hnb_a]; exact hnb_p.1.1
                exfalso; exact hpl_ge hnz j (by rw [hpl8]; exact hj) nb hnb_r hnb_a
              · unfold ResolutionCapacity pendingArpCount pendingNdCount
                rw [hs'up, hs3_up, hs'n, hs3_n, hc_val']
                have hparts : s1.nd.cache.val = s1.nd.cache.val.take v.val ++ ev :: s1.nd.cache.val.drop (v.val + 1) := by
                  have hget : s1.nd.cache.val[v.val]'hvlt = ev := by
                    have := List.getElem?_eq_getElem hvlt; rw [hread_v, Option.some.injEq] at this; exact this.symm
                  conv_lhs => rw [← List.take_append_drop v.val s1.nd.cache.val, List.drop_eq_getElem_cons hvlt, hget]
                have htake : (s1.nd.cache.val.take v.val).length = v.val := by
                  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hvlt)]
                have hupd : s1.nd.cache.val.set v.val p' =
                    s1.nd.cache.val.take v.val ++ p' :: s1.nd.cache.val.drop (v.val + 1) := by
                  conv_lhs => rw [hparts, List.set_append, htake, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
                have hcnt_rel : (s1.nd.cache.val.set v.val p').countP isPendingNd + (if isPendingNd ev then 1 else 0) =
                    s1.nd.cache.val.countP isPendingNd + (if isPendingNd p' then 1 else 0) := by
                  rw [hupd]; conv_rhs => rw [hparts]
                  simp only [List.countP_append, List.countP_cons]
                  cases isPendingNd ev <;> cases isPendingNd p' <;> simp <;> omega
                have hev_delta : (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) =
                    if isPendingNd ev then 1 else 0 := by
                  unfold isPendingNd
                  by_cases hnz : ev.address ≠ 0#u128
                  · cases ev.entry.reach <;> cases ev.failed <;> simp [hnz]
                  · simp [hnz]
                rw [hev_delta]
                change s1.owed_up_len.val + (if isPendingNd ev = true then 1 else 0) + pendingArpCount s1 +
                  (s1.nd.cache.val.set v.val p').countP isPendingNd ≤ 32
                unfold pendingNdCount at h2
                cases hev_p : isPendingNd ev <;> cases hp'_p : isPendingNd p' <;> simp [hev_p, hp'_p] at hcnt_rel ⊢ <;> omega
            · apply hr1.1.replace_nd hread_v (hs'n.trans hs3_n) hc_val'
              have hnp : isPendingNd p' = false := by
                unfold isPendingNd; rw [hp'_e]
                cases hrch : en.reach <;> simp [hrch] at hinc ⊢
              have hev_delta : (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) =
                  if isPendingNd ev then 1 else 0 := by
                unfold isPendingNd
                by_cases hnz : ev.address ≠ 0#u128
                · cases ev.entry.reach <;> cases ev.failed <;> simp [hnz]
                · simp [hnz]
              rw [hs'up, hs3_up, hev_delta, hnp]
              cases isPendingNd ev <;> simp
          exact ⟨⟨hcap', hnodup'', by rw [hs'unot, hs3_un]; exact hr1.2.2⟩,
            hs'n.trans (hs3_n.trans arpAfterRouter),
            by rw [hs3_ow, owedLenAfterRouter] at hs'ow; exact hs'ow⟩
        obtain ⟨same, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨reach, incomplete⟩, reachRead, h⟩ := result_bind_eq_ok h
        have reachEq : reach = en.reach := by
          cases kind : en.reach <;> rw [kind, Result.ok.injEq, Prod.mk.injEq] at reachRead <;>
            exact reachRead.1.symm
        simp only [uncurry_apply_pair] at h
        by_cases exhausted : (decide (s1.resolution_serial = core.num.U64.MAX) &&
            (decide (pl = 8#usize) || ev.failed || decide (¬ same = true)) && incomplete) = true
        · rw [ite_eq_left exhausted, ok.injEq] at h
          subst h
          exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
        rw [ite_eq_right exhausted] at h
        by_cases hcond : ((pl = 8#usize) && (ev.address != 0#u128)) = true
        · rw [ite_eq_left hcond] at h
          have hev_nz : ev.address ≠ 0#u128 := by
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond; exact hcond.2
          obtain ⟨⟨b2, s2⟩, hgu, h⟩ := result_bind_eq_ok h
          obtain ⟨evictArp, evictNd, evictOwedLen, evictNotices, refusedUnchanged, acceptedNotice⟩ :=
            give_up_place_fields hgu
          simp only [uncurry_apply_pair] at h
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
            rw [refusedUnchanged rfl]
            exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨s3, hne, h⟩ := result_bind_eq_ok h
            obtain ⟨noteArp, noteCache, noteUpLen, noteOwedLen⟩ := note_ns_evicted_fields hne
            have hs3_un : s3.upward_notices = s1.upward_notices := by
              rw [note_ns_evicted_spec, ok.injEq] at hne; rw [← hne]; exact evictNotices
            have hs3_up : s3.owed_up_len.val = s1.owed_up_len.val +
                (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) := by
              rw [noteUpLen, acceptedNotice rfl, ite_eq_left hev_nz]
              rfl
            read_finish_state s3
            exact hfin_fresh _ _ h (noteArp.trans evictArp) (noteCache.trans (congrArg nd.Nd.cache evictNd))
              (noteOwedLen.trans evictOwedLen) hs3_un hs3_up rfl (by rw [reachEq]) rfl
        · rw [ite_eq_right hcond] at h
          have hev_z : ev.address = 0#u128 := by
            simp only [hpl8, decide_true, Bool.true_and, bne_iff_ne, not_not] at hcond
            exact hcond
          read_finish_state s1
          exact hfin_fresh _ _ h rfl rfl rfl rfl (by simp [hev_z]) rfl (by rw [reachEq]) rfl
    · rw [ite_eq_right hpl8] at h
      have hpl_lt8 : pl.val < 8 := by have : pl.val ≠ 8 := fun e => hpl8 (UScalar.eq_of_val_eq e); omega
      obtain ⟨haddr_nz, nb0, hread0, hnb0_a⟩ := hpl_lt hpl_lt8
      simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨cur, hcur, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hread_cur⟩ := slice_index_ok_bounds s1.nd.cache pl cur hcur
      have hcur_eq : cur = nb0 := by rw [hread0, Option.some.injEq] at hread_cur; exact hread_cur.symm
      subst cur
      obtain ⟨same, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨reach, incomplete⟩, reachRead, h⟩ := result_bind_eq_ok h
      have reachEq : reach = en.reach := by
        cases kind : en.reach <;> rw [kind, Result.ok.injEq, Prod.mk.injEq] at reachRead <;>
          exact reachRead.1.symm
      simp only [uncurry_apply_pair] at h
      by_cases exhausted : (decide (s1.resolution_serial = core.num.U64.MAX) &&
          (decide (pl = 8#usize) || nb0.failed || decide (¬ same = true)) && incomplete) = true
      · rw [ite_eq_left exhausted, ok.injEq] at h
        subst h
        exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
      rw [ite_eq_right exhausted] at h
      have hcond_f : ((pl = 8#usize) && (nb0.address != 0#u128)) = false := by simp [hpl8]
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at h
      read_finish_state s1
      obtain ⟨hs'n, hs'up, hs'ow, _, ⟨p', hc_val, hp'_a, hp'_e, hp'_f⟩, hs'unot⟩ := finish_apply6_cache_update h
      have entry : p'.entry = en := by rw [hp'_e, reachEq]
      have hnodup' : CacheNodup s' := cacheNodup_set_same_addr hr1.2.1 hread0 hc_val (hp'_a.trans hnb0_a.symm)
      have hcap' : ResolutionCapacity s' := by
        by_cases hinc : en.reach = .Incomplete
        · rcases hroom1 with h1 | h2
          · obtain ⟨j, hj, nb, hnb_r, hnb_p, hnb_a⟩ := h1 en rfl hinc
            have hjeq : j = pl.val := by
              by_contra hne
              exact hr1.2.1 j pl.val hj hpl_lt8 hne nb nb0 hnb_r hread0 (hnb_a ▸ haddr_nz) (hnb0_a ▸ haddr_nz) (hnb_a.trans hnb0_a.symm)
            subst hjeq
            have hnb_eq : nb = nb0 := by rw [hread0, Option.some.injEq] at hnb_r; exact hnb_r.symm
            subst hnb_eq
            apply hr1.1.replace_nd hread0 hs'n hc_val
            rw [hs'up, hnb_p]; cases isPendingNd p' <;> simp
          · unfold ResolutionCapacity pendingArpCount pendingNdCount
            rw [hs'up, hs'n, hc_val]
            have hle1 := countP_set_le_add_one isPendingNd s1.nd.cache.val pl.val p' (by rw [cache_len_8]; exact hpl_lt8)
            change s1.owed_up_len.val + pendingArpCount s1 + (s1.nd.cache.val.set pl.val p').countP isPendingNd ≤ 32
            unfold pendingNdCount at h2; omega
        · apply hr1.1.replace_nd hread0 hs'n hc_val
          have hnp : isPendingNd p' = false := by
            unfold isPendingNd; rw [entry]
            cases hrch : en.reach <;> simp [hrch] at hinc ⊢
          rw [hs'up, hnp]; simp
      exact ⟨⟨hcap', hnodup', by rw [hs'unot]; exact hr1.2.2⟩, hs'n.trans arpAfterRouter,
        by rw [owedLenAfterRouter] at hs'ow; exact hs'ow⟩

/-! ## Section 3: `neighbour_timer`, `timers`, `resolve6_now`, `resolve6`, `prune_owed` -/

theorem neighbour_timer_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {j : Nat} {n n0 : nd.Neighbour6}
    (hr : ResCapInv s) (hj : j < 8) (hread : s.nd.cache.val[j]? = some n0)
    (haddr : n.address = n0.address) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = n0.failed) (hreach : n.entry.reach = n0.entry.reach)
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.neighbour_timer at h
  cases hnf : n.failed with
  | true =>
    simp only [hnf, ↓reduceIte] at h
    exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun _ hc => by cases hc) h).1
  | false =>
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
    cases hrc : n.entry.reach with
    | Incomplete =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        by_cases below : n.sent < nd.MAX_MULTICAST_SOLICIT
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_resend hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          have hpend : isPendingNd n0 = true := by
            unfold isPendingNd; rw [← haddr, ← hfl, ← hreach, hnf, hrc]
            simp [hnz]
          have hno_u : ({ nd.NO_ACTIONS with solicit := .Multicast } : nd.Actions).queued ≠ .Unreachable := by
            simp [LinkEffect.no_actions_eq]
          exact (apply6_resCapInv hr hno_u (Or.inl fun _ _ _ => ⟨j, hj, n0, hread, hpend, haddr.symm⟩) h).1
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_unreachable hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          simp only [LinkEffect.no_actions_eq] at h
          unfold discovery.Link.apply6 at h
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
          have hpend : isPendingNd n0 = true := by
            unfold isPendingNd; rw [← haddr, ← hfl, ← hreach, hnf, hrc]
            simp [hnz]
          exact fail_resolution6_preserves_resCapInv hr hj hread hpend haddr.symm h
      · rw [ok.injEq] at h; subst h; exact hr
    | Reachable =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        rw [LinkEffect.nud_step_reachable_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
        rcases hnud with ⟨rfl, rfl⟩
        exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq])
          (Or.inl fun _ heq hinc => by cases heq; simp at hinc) h).1
      · rw [ok.injEq] at h; subst h; exact hr
    | Stale =>
      simp only [hrc, ok.injEq] at h; subst h; exact hr
    | Delay =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        rw [LinkEffect.nud_step_delay_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
        rcases hnud with ⟨rfl, rfl⟩
        exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq])
          (Or.inl fun _ heq hinc => by cases heq; simp at hinc) h).1
      · rw [ok.injEq] at h; subst h; exact hr
    | Probe =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        by_cases below : n.sent < nd.MAX_UNICAST_SOLICIT
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          have hno_u : ({ nd.NO_ACTIONS with solicit := .Unicast } : nd.Actions).queued ≠ .Unreachable := by
            simp [LinkEffect.no_actions_eq]
          exact (apply6_resCapInv hr hno_u
            (Or.inl fun _ heq hinc => by cases heq; rw [hrc] at hinc; cases hinc) h).1
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun _ hc => by cases hc) h).1
      · rw [ok.injEq] at h; subst h; exact hr

theorem timers_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.timers Mem s now = ok s') :
    ResCapInv s' := by
  have hloop0 : ∀ (m : Nat) (x y : ArrayLink) (k : Usize),
      k.val ≤ x.nd.own_len.val → x.nd.own_len.val - k.val = m → ResCapInv x →
      discovery.Link.timers_loop0 Mem x now k = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd.own, y.nd.own_len, y.nd.cache, y.nd.routers, y.nd.base_reachable_ms, y.nd.reachable_ms,
         y.nd.retrans_ms, y.nd.cur_hop_limit, y.nd.link_mtu, y.nd.dad_transmits,
         y.nd.solicitations, y.nd.solicit_at, y.nd.random, y.nd.nonces, y.nd.generation, y.nd.router_told, y.nd.router_next, y.nd.dests, y.nd.enabled,
         y.nd.enabled_at, y.nd.rs_delay, y.nd.last_rs, y.nd.ns_unheld, y.nd.dest_next, y.owed,
         y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len, y.upward_notices, y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hrx hl
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (show ¬ (k < x.nd.own_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨neighbours, cache, owed, upward⟩ :
          x.neighbours = y.neighbours ∧ x.nd.cache = y.nd.cache ∧
            x.owed_up_len = y.owed_up_len ∧ x.upward_notices = y.upward_notices := by
        tauto
      exact resCapInv_frame hrx neighbours.symm cache.symm (by rw [← owed]) upward.symm
    | succ m ih =>
      intro x y k hk hm hrx hl
      have hlt : k < x.nd.own_len := by scalar_tac
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
      have hx1_r : ResCapInv x1 ∧ x1.nd.own_len = x.nd.own_len := by
        split_ifs at hx1
        · exact dad_timer_preserves_resCapInv hx1 hrx
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨hrx, rfl⟩
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact ih x1 y r (by rw [hx1_r.2]; omega) (by rw [hx1_r.2]; omega) hx1_r.1 hl
  have hloop1 : ∀ (m : Nat) (x y : ArrayLink) (k : Usize),
      k.val ≤ 8 → 8 - k.val = m → ResCapInv x →
      discovery.Link.timers_loop1 Mem x now k = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hrx hl
      rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
        ite_eq_right (show ¬ (k < 8#usize) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, _, _, _, _, _, _, _, hnb, _, _, _, _, _, hnd, _, _, _, _, _, houl, hun, _, _, _, _⟩
      exact resCapInv_frame hrx hnb.symm (congrArg nd.Nd.cache hnd.symm)
        (by rw [houl]) hun.symm
    | succ m ih =>
      intro x y k hk hm hrx hl
      have hlt : k < 8#usize := by scalar_tac
      rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt] at hl
      simp only [array_as_ref_eq, Std.bind_ok] at hl
      obtain ⟨n, hn, hl⟩ := result_bind_eq_ok hl
      obtain ⟨hk8, hread_n⟩ := slice_index_ok_bounds x.nd.cache k n hn
      rw [cache_len_8] at hk8
      obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
      have hrx1 : ResCapInv x1 := by
        by_cases hnz : n.address ≠ 0#u128
        · have hbnz : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
          simp only [hbnz, ↓reduceIte] at hx1
          obtain ⟨⟨s1, b⟩, hs1, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          split_ifs at hx1
          · simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hx1
            obtain ⟨⟨entry, back⟩, him, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, hread_e, hback⟩ := slice_index_mut_ok_bounds x.nd.cache k entry back him
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨⟨dl, bk⟩, hbk, hx1⟩ := result_bind_eq_ok hx1
            have hbk_id : bk = fun s3 => s3 := by
              split_ifs at hbk
              · obtain ⟨_, -, hbk⟩ := result_bind_eq_ok hbk
                obtain ⟨_, -, hbk⟩ := result_bind_eq_ok hbk
                rw [ok.injEq, Prod.mk.injEq] at hbk; exact hbk.2.symm
              · rw [ok.injEq, Prod.mk.injEq] at hbk; exact hbk.2.symm
            subst hbk_id
            simp only [uncurry_apply_pair, ok.injEq] at hx1; subst hx1
            refine ⟨hrx.1.replace_nd hread_e rfl (hback _) (by simp [isPendingNd]),
              cacheNodup_set_same_addr hrx.2.1 hread_e (hback _) rfl, hrx.2.2⟩
          · obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            split_ifs at hx1
            · exact neighbour_timer_preserves_resCapInv hrx hk8 hread_n rfl hnz rfl rfl hx1
            · rw [ok.injEq] at hx1; subst hx1; exact hrx
        · have hbnz : (n.address != 0#u128) = false := by rw [bne_eq_false_iff_eq]; exact Classical.not_not.mp hnz
          simp only [hbnz, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1; exact hrx
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact ih x1 y r (by omega) (by omega) hrx1 hl
  have hloop2 : ∀ (m : Nat) (x y : ArrayLink) (k : Usize),
      k.val ≤ 2 → 2 - k.val = m → ResCapInv x →
      discovery.Link.timers_loop2 Mem x now k = ok (LinkLayerNdBridge.timerLinkFields y) → ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm cap run
      rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok,
        ite_eq_right (show ¬ (k < 2#usize) by scalar_tac), ok.injEq] at run
      simp only [LinkLayerNdBridge.timerLinkFields, Prod.mk.injEq] at run
      rcases run with ⟨_, _, _, _, _, _, _, _, _, arp, _, _, _, _, _, ndEq, _, _, _, _, _, owed, upward, _, _, _, _⟩
      exact resCapInv_frame cap arp.symm (congrArg nd.Nd.cache ndEq.symm) (by rw [owed]) upward.symm
    | succ m ih =>
      intro x y k hk hm cap run
      have inside : k < 2#usize := by scalar_tac
      rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_left inside] at run
      obtain ⟨_, -, run⟩ := result_bind_eq_ok run
      obtain ⟨_, -, run⟩ := result_bind_eq_ok run
      obtain ⟨_, -, run⟩ := result_bind_eq_ok run
      obtain ⟨next, update, run⟩ := result_bind_eq_ok run
      have nextCap : ResCapInv next := by
        split at update
        · obtain ⟨⟨_, _⟩, -, update⟩ := result_bind_eq_ok update
          obtain ⟨_, -, update⟩ := result_bind_eq_ok update
          obtain ⟨_, hdrop, update⟩ := result_bind_eq_ok update
          have cache := drop_router_cache hdrop
          exact routers_changed_preserves_resCapInv update (resCapInv_frame cap rfl cache (le_refl _))
        · rw [ok.injEq] at update; rw [← update]
          exact cap
      obtain ⟨nextIndex, hnext, run⟩ := result_bind_eq_ok run
      obtain ⟨r, step, value⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [step, ok.injEq] at hnext; subst hnext
      have one : (1#usize).val = 1 := rfl
      exact ih next y r (by omega) (by omega) nextCap run
  unfold discovery.Link.timers at h
  obtain ⟨r0, hr0, h⟩ := result_bind_eq_ok h
  rcases r0 with ⟨m, rl, dmtu, a, t, i, a1, bc0, bl0, t1, nu_, nh_, i1, u, serial0, t2, i2, t3, t4, i3, i4, i5, i6, i7, i8, i9,
    i10, i11, nc, i12, told, rn, a2, e, i13, i14, w, w1, i15, t5, i16, i17, a3, i18, i19, unot0, i20, i21, i22, dfr0, ldf0, pdf0⟩
  let nd0 : ArrayNd := {
    own := t2, own_len := i2, cache := t3, routers := t4, base_reachable_ms := i3,
    reachable_ms := i4, retrans_ms := i5, cur_hop_limit := i6, link_mtu := i7,
    dad_transmits := i8, solicitations := i9, solicit_at := i10,
    random := i11, nonces := nc, generation := i12, router_told := told, router_next := rn, dests := a2, enabled := e, enabled_at := i13,
    rs_delay := i14, last_rs := w, ns_unheld := w1, dest_next := i15 }
  let s0 : ArrayLink := {
    medium := m, receive_limit := rl, device_mtu := dmtu, address := a, addresses := t, addresses_len := i, ipv4_broadcasts := a1,
    broadcasts_capacity := bc0, broadcasts_len := bl0,
    neighbours := t1, neighbours_used := nu_, neighbour_hint := nh_, keep_ms := i1, unreachable_ms := u, resolution_serial := serial0, nd := nd0,
    owed := t5, owed_start := i16, owed_len := i17, owed_up := a3, owed_up_start := i18,
    owed_up_len := i19, upward_notices := unot0, now := i20, due := i21, arp_due := i22,
    deferred := dfr0, last_deferral := ldf0, prior_deferral := pdf0 }
  have hrs0 : ResCapInv s0 := hloop0 s.nd.own_len.val s s0 0#usize (Nat.zero_le _) (by simp) hr hr0
  simp only [uncurry_apply_pair] at h
  obtain ⟨r1, hr1, h⟩ := result_bind_eq_ok h
  rcases r1 with ⟨m1, rl1, dmtu1, a4, t6, i23, a5, bc1, bl1, t7, nu1_, nh1_, i24, u1, serial1, n, t8, i25, i26, a6, i27, i28, unot1, i29, i30, i31, dfr, ldf, pdf⟩
  let s1 : ArrayLink := {
    medium := m1, receive_limit := rl1, device_mtu := dmtu1, address := a4, addresses := t6, addresses_len := i23, ipv4_broadcasts := a5,
    broadcasts_capacity := bc1, broadcasts_len := bl1,
    neighbours := t7, neighbours_used := nu1_, neighbour_hint := nh1_, keep_ms := i24, unreachable_ms := u1, resolution_serial := serial1, nd := n, owed := t8, owed_start := i25, owed_len := i26,
    owed_up := a6, owed_up_start := i27, owed_up_len := i28, upward_notices := unot1, now := i29, due := i30,
    arp_due := i31, deferred := dfr, last_deferral := ldf, prior_deferral := pdf }
  have hrs1 : ResCapInv s1 := hloop1 8 s0 s1 0#usize (by decide) rfl hrs0 hr1
  simp only [uncurry_apply_pair] at h
  obtain ⟨r2, hr2, h⟩ := result_bind_eq_ok h
  rcases r2 with ⟨med, recv, mtu, mac, addresses, addrLen, broadcasts, bcCap, bcLen,
    neighbours, used, hint, keep, unreachable, serial2, nd1, owed, owedStart, owedLen,
    owedUp, upStart, upLen, upward, clock, due, arpDue, deferred, lastDef, priorDef⟩
  let s2 : ArrayLink := {
    medium := med, receive_limit := recv, device_mtu := mtu, address := mac,
    addresses := addresses, addresses_len := addrLen, ipv4_broadcasts := broadcasts,
    broadcasts_capacity := bcCap, broadcasts_len := bcLen, neighbours := neighbours,
    neighbours_used := used, neighbour_hint := hint, keep_ms := keep, unreachable_ms := unreachable, resolution_serial := serial2,
    nd := nd1, owed := owed, owed_start := owedStart, owed_len := owedLen,
    owed_up := owedUp, owed_up_start := upStart, owed_up_len := upLen, upward_notices := upward,
    now := clock, due := due, arp_due := arpDue, deferred := deferred, last_deferral := lastDef,
    prior_deferral := priorDef }
  have hrs2 : ResCapInv s2 := hloop2 2 s1 s2 0#usize (by decide) rfl hrs1 hr2
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hrs2 rfl rfl (le_refl _)

private theorem resolve6_now_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6_now Mem s now addr = ok s') :
    ResCapInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split_ifs at h
  · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
  · obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
    rw [cache_len_eq, Std.bind_ok] at h
    split_ifs at h
    · simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨en, hen, h⟩ := result_bind_eq_ok h
      obtain ⟨hpl8, hread⟩ := slice_index_ok_bounds s.nd.cache pl en hen
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
        | true =>
          simp only [↓reduceIte] at h
          rw [has_resolution_credit_spec s true (resCapInv_owed_up_len_le hr), ok.injEq, decide_eq_true_eq] at hbcr
          obtain ⟨s1, hne, h⟩ := result_bind_eq_ok h
          obtain ⟨noteArp, noteCache, noteUpLen, noteOwedLen⟩ := note_ns_evicted_fields hne
          simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨sl2, hsl2, h⟩ := result_bind_eq_ok h
          obtain ⟨_, hc_val⟩ := slice_update_ok_bounds s1.nd.cache pl nd.NO_NEIGHBOUR6 sl2 hsl2
          let s2 : ArrayLink := { s1 with nd := { s1.nd with cache := arrayMutBack s1.nd.cache sl2 } }
          have hc_val' : s2.nd.cache.val = s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            change (arrayMutBack s1.nd.cache sl2).val = _; rw [hc_val, noteCache]
          have hr2 : ResCapInv s2 := ⟨hr.1.replace_nd hread noteArp hc_val' (by rw [noteUpLen]; simp [isPendingNd, LinkEffect.no_neighbour6_eq]),
            cacheNodup_set_zero hr.2.1 hc_val', by
              change s1.upward_notices.val ≤ 16
              rw [note_ns_evicted_spec, ok.injEq] at hne; rw [← hne]; exact hr.2.2⟩
          have hroom2 : s2.owed_up_len.val + pendingArpCount s2 + pendingNdCount s2 < 32 := by
            have hcnt : pendingNdCount s2 ≤ pendingNdCount s := by
              unfold pendingNdCount; rw [hc_val']
              have hparts : s.nd.cache.val = s.nd.cache.val.take pl.val ++ en :: s.nd.cache.val.drop (pl.val + 1) := by
                have hget : s.nd.cache.val[pl.val]'hpl8 = en := by
                  have := List.getElem?_eq_getElem hpl8; rw [hread, Option.some.injEq] at this; exact this.symm
                conv_lhs => rw [← List.take_append_drop pl.val s.nd.cache.val, List.drop_eq_getElem_cons hpl8, hget]
              have htake : (s.nd.cache.val.take pl.val).length = pl.val := by
                rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpl8)]
              have hupd : s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 =
                  s.nd.cache.val.take pl.val ++ nd.NO_NEIGHBOUR6 :: s.nd.cache.val.drop (pl.val + 1) := by
                conv_lhs => rw [hparts, List.set_append, htake, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
              rw [hupd]; conv_rhs => rw [hparts]
              simp only [List.countP_append, List.countP_cons]
              have hzero : isPendingNd nd.NO_NEIGHBOUR6 = false := by simp [isPendingNd, LinkEffect.no_neighbour6_eq]
              rw [hzero]
              cases hpe : isPendingNd en <;> simp
            have hnb2 : pendingArpCount s2 = pendingArpCount s := by unfold pendingArpCount; exact congrArg (fun x => x.val.countP isPendingArp) noteArp
            have hup2 : s2.owed_up_len = s.owed_up_len := noteUpLen
            have hlt32 := hbcr.2
            rw [hup2, hnb2]; omega
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          rw [cache_len_eq, Std.bind_ok] at h
          split at h
          · rw [ok.injEq] at h; subst h; exact ⟨hr2, by change s1.owed_len.val ≤ _; rw [noteOwedLen]⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split at h
            · rw [ok.injEq] at h; subst h; exact ⟨hr2, by change s1.owed_len.val ≤ _; rw [noteOwedLen]⟩
            · obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              have hno_u : act.queued ≠ .Unreachable := by
                rw [LinkEffect.nud_step_none_send, ok.injEq, Prod.mk.injEq] at hnud
                rw [← hnud.2]; simp [LinkEffect.no_actions_eq]
              have keep : act.routers = .Keep := by
                rw [LinkEffect.nud_step_none_send, ok.injEq, Prod.mk.injEq] at hnud
                rw [← hnud.2, LinkEffect.no_actions_eq]
              obtain ⟨capacity, _, owedLen⟩ := apply6_resCapInv hr2 hno_u (Or.inr ⟨keep, hroom2⟩) h
              exact ⟨capacity, by change s'.owed_len.val ≤ s1.owed_len.val at owedLen; rwa [noteOwedLen] at owedLen⟩
      · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
    · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
      · obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
        | true =>
          simp only [↓reduceIte] at h
          rw [has_resolution_credit_spec s true (resCapInv_owed_up_len_le hr), ok.injEq, decide_eq_true_eq] at hbcr
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split at h
          · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split at h
            · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
            · obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              have hno_u : act.queued ≠ .Unreachable := by
                rw [LinkEffect.nud_step_none_send, ok.injEq, Prod.mk.injEq] at hnud
                rw [← hnud.2]; simp [LinkEffect.no_actions_eq]
              have keep : act.routers = .Keep := by
                rw [LinkEffect.nud_step_none_send, ok.injEq, Prod.mk.injEq] at hnud
                rw [← hnud.2, LinkEffect.no_actions_eq]
              have hap := apply6_resCapInv hr hno_u (Or.inr ⟨keep, by have := hbcr.2; omega⟩) h
              exact ⟨hap.1, hap.2.2⟩

theorem resolve6_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6 Mem s now addr = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨bdis, -, h⟩ := result_bind_eq_ok h
  obtain ⟨bmc, -, h⟩ := result_bind_eq_ok h
  by_cases hskip : (((bdis || decide (addr = 0#u128)) || decide (addr = 1#u128)) || bmc) = true
  · rw [ite_eq_left hskip, ok.injEq] at h; subst h; exact hr
  · rw [ite_eq_right hskip] at h
    obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
    have hr1 : ResCapInv s1 := by
      by_cases hge : now >= s.due
      · rw [ite_eq_left hge] at hs1; exact timers_preserves_resCapInv hr hs1
      · rw [ite_eq_right hge, ok.injEq] at hs1; subst hs1; exact hr
    exact (resolve6_now_preserves_resCapInv hr1 h).1

theorem prune_owed_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.prune_owed Mem s now = ok s') :
    ResCapInv s' := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := by
    split_ifs at hs1
    · exact timers_preserves_resCapInv hr hs1
    · rw [ok.injEq] at hs1; subst hs1; exact hr
  have frame := expire_anycast_owed_fields h
  exact resCapInv_frame hr1 frame.1 (congrArg nd.Nd.cache frame.2.1)
    (by rw [frame.2.2.1]) frame.2.2.2

/-! ## Section 4: ND Receive (`discovery`) and ARP (`learn`, `arp`, `arp_frame`) -/

theorem entry_some_pending {s : ArrayLink} {addr : U128} {b : nd.Entry}
    (h : nd.Nd.entry Mem s.nd addr = ok (some b)) (hinc : b.reach = .Incomplete) :
    ∃ j < 8, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr := by
  obtain ⟨oe, hoe, hsome, -⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
  rw [h, ok.injEq] at hoe; subst hoe
  obtain ⟨hnz, j, hj, nb, hread, haddr, hen, hnf⟩ := hsome b rfl
  refine ⟨j, hj, nb, hread, ?_, haddr⟩
  unfold isPendingNd; rw [haddr, hnf, hen, hinc]; simp [hnz]

theorem advertised_preserves_resCapInv {s s' : ArrayLink} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.advertised Mem s now target flags tlla = ok s') :
    ResCapInv s' := by
  have hna : ∀ (r sol ov : Bool) (hcf : Result discovery.Confirmed) (happly : (do
      let before ← nd.Nd.entry Mem s.nd target
      let (after1, actions) ← nd.na_update r sol ov tlla before
      let confirmed ← hcf
      discovery.Link.apply6 Mem s now target after1 actions confirmed) = ok s'), ResCapInv s' := by
    intro r sol ov hcf h1
    obtain ⟨before, hbef, h1⟩ := result_bind_eq_ok h1
    obtain ⟨⟨aft, act⟩, hupd, h1⟩ := result_bind_eq_ok h1
    obtain ⟨conf, -, h1⟩ := result_bind_eq_ok h1
    have hprops : act.queued ≠ .Unreachable ∧
        (∀ en, aft = some en → en.reach = .Incomplete → ∃ b, before = some b ∧ b.reach = .Incomplete) := by
      unfold nd.na_update at hupd
      cases before with
      | none =>
        rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
        exact ⟨by simp [LinkEffect.no_actions_eq], fun _ hc => by cases hc⟩
      | some b =>
        dsimp only at hupd
        obtain ⟨⟨ir, _⟩, -, hupd⟩ := result_bind_eq_ok hupd; simp only [uncurry_apply_pair] at hupd
        obtain ⟨rtrs, -, hupd⟩ := result_bind_eq_ok hupd
        obtain ⟨⟨rc, b1⟩, hrc, hupd⟩ := result_bind_eq_ok hupd; simp only [uncurry_apply_pair] at hupd
        cases hbrc : b.reach with
        | Incomplete =>
          rw [hbrc, ok.injEq, Prod.mk.injEq] at hrc; rcases hrc with ⟨rfl, rfl⟩
          simp only [↓reduceIte] at hupd
          unfold nd.na_incomplete at hupd
          cases tlla with
          | none =>
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨by simp [LinkEffect.no_actions_eq], fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
          | some _ =>
            dsimp only at hupd
            obtain ⟨rch, -, hupd⟩ := result_bind_eq_ok hupd
            obtain ⟨_, -, hupd⟩ := result_bind_eq_ok hupd
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨(by intro hc; cases hc), fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
        | Reachable | Stale | Delay | Probe =>
          rw [hbrc, ok.injEq, Prod.mk.injEq] at hrc; rcases hrc with ⟨rfl, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hupd
          unfold nd.na_complete at hupd
          obtain ⟨⟨en1, ch1⟩, hen1, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hen1_r : en1.reach = b.reach := by
            cases tlla with
            | none => rw [ok.injEq, Prod.mk.injEq] at hen1; rw [← hen1.1]; exact hbrc.symm
            | some _ =>
              dsimp only at hen1; obtain ⟨_, -, hen1⟩ := result_bind_eq_ok hen1
              rw [ok.injEq, Prod.mk.injEq] at hen1; rw [← hen1.1]; exact hbrc.symm
          obtain ⟨⟨en2, _⟩, hen2, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hen2_r : en2.reach = b.reach := by
            cases tlla <;> (rw [ok.injEq, Prod.mk.injEq] at hen2; rw [← hen2.1]; exact hen1_r)
          obtain ⟨act1, hact1, hupd⟩ := result_bind_eq_ok hupd
          have hno_u : act1.queued ≠ .Unreachable := by
            by_cases hcnd : ((¬ ov) && ch1) = true
            · rw [ite_eq_left hcnd, ok.injEq] at hact1; subst hact1; simp [LinkEffect.no_actions_eq]
            · rw [ite_eq_right hcnd, ok.injEq] at hact1; subst hact1; intro hc; cases hc
          obtain ⟨⟨_, rch⟩, hrch, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hrch_ni : rch ≠ .Incomplete := by
            by_cases hcnd : ((¬ ov) && ch1) = true
            · rw [ite_eq_left hcnd] at hrch
              obtain ⟨⟨r1, b2⟩, hr1, hrch⟩ := result_bind_eq_ok hrch
              simp only [uncurry_apply_pair] at hrch
              have hr1_eq : r1 = en2.reach := by
                cases h2 : en2.reach <;> rw [h2] at hr1 <;> (rw [ok.injEq, Prod.mk.injEq] at hr1; exact hr1.1.symm)
              obtain ⟨r2, hr2, hrch⟩ := result_bind_eq_ok hrch
              rw [ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]
              cases b2 with
              | true => simp only [↓reduceIte, ok.injEq] at hr2; subst hr2; intro hc; cases hc
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hr2; subst hr2; rw [hr1_eq, hen2_r, hbrc]; intro hc; cases hc
            · rw [ite_eq_right hcnd] at hrch
              cases sol with
              | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]; intro hc; cases hc
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hrch
                cases ch1 with
                | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]; intro hc; cases hc
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2, hen2_r, hbrc]; intro hc; cases hc
          obtain ⟨⟨_, _⟩, -, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          split_ifs at hupd
          · rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
          · obtain ⟨_, -, hupd⟩ := result_bind_eq_ok hupd
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
    exact (apply6_resCapInv hr hprops.1 (Or.inl fun en heq hinc => by
      obtain ⟨b, hb, hbinc⟩ := hprops.2 en heq hinc
      exact entry_some_pending (hb ▸ hbef) hbinc) h1).1
  unfold discovery.Link.advertised at h
  obtain ⟨at', -, h⟩ := result_bind_eq_ok h
  rcases flags with ⟨r, sol, ov⟩
  by_cases hlt : at' < s.nd.own_len
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, b0⟩, -, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases b0 with
    | true => simp only [↓reduceIte] at h; exact found_duplicate_preserves_resCapInv h hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | true => simp only [↓reduceIte, ok.injEq] at h; subst h; exact hr
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hna r sol ov _ h
  · rw [ite_eq_right hlt] at h; exact hna r sol ov _ h

theorem solicited_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {target : U128} {read : ndwire.Read}
    (hr : ResCapInv s) (h : discovery.Link.solicited Mem s now env target read = ok s') :
    ResCapInv s' := by
  have hns_props : ∀ (bef aft : Option nd.Entry), nd.ns_learn env.source read.slla bef = ok aft →
      ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
    intro bef aft hlrn en heq hinc
    unfold nd.ns_learn at hlrn
    split_ifs at hlrn
    · rw [ok.injEq] at hlrn; subst hlrn; exact ⟨en, heq, hinc⟩
    · cases hslla : read.slla with
      | none => rw [hslla, ok.injEq] at hlrn; subst hlrn; exact ⟨en, heq, hinc⟩
      | some _ =>
        rw [hslla] at hlrn
        cases bef with
        | none => rw [ok.injEq] at hlrn; subst hlrn; cases heq; cases hinc
        | some b =>
          dsimp only at hlrn
          obtain ⟨_, -, hlrn⟩ := result_bind_eq_ok hlrn
          split_ifs at hlrn
          · rw [ok.injEq] at hlrn; rw [← hlrn] at heq; cases heq; exact ⟨en, rfl, hinc⟩
          · rw [ok.injEq] at hlrn; rw [← hlrn] at heq; cases heq; cases hinc
  unfold discovery.Link.solicited at h
  simp -zeta only [↓LinkLayerState.host_bind] at h
  obtain ⟨at', -, h⟩ := result_bind_eq_ok h
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left heq, ok.injEq] at h; subst h; exact hr
  · rw [ite_eq_right heq] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨own, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, b0⟩, -, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | true => simp only [↓reduceIte] at h; exact found_duplicate_preserves_resCapInv h hr
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨b_adm, s1⟩, hadm, h⟩ := result_bind_eq_ok h
        have hr1 : ResCapInv s1 := by
          cases (LinkEffect.admit_solicited_effect Mem _ _ b_adm s1).mp hadm with
          | run _ prune _ =>
            cases prune with
            | pruned _ run => exact prune_owed_preserves_resCapInv hr run
            | spare => exact hr
        simp only [uncurry_apply_pair] at h
        cases b_adm with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr1
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨bef, hbef, h⟩ := result_bind_eq_ok h
          obtain ⟨aft, haft, h⟩ := result_bind_eq_ok h
          obtain ⟨s2, hap, h⟩ := result_bind_eq_ok h
          have hr2 : ResCapInv s2 :=
            (apply6_resCapInv hr1 (by simp [LinkEffect.no_actions_eq])
              (Or.inl fun en heq hinc => by
                obtain ⟨b, hb, hbinc⟩ := hns_props bef aft haft en heq hinc
                exact entry_some_pending (hb ▸ hbef) hbinc) hap).1
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨o1, -, h⟩ := result_bind_eq_ok h
          cases o1 with
          | none => rw [ok.injEq] at h; subst h; exact hr2
          | some _ =>
            dsimp only at h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            cases hac : own.anycast <;> (
              simp only [hac, ↓reduceIte, Bool.false_eq_true] at h
              obtain ⟨⟨_, s3⟩, how, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair, ok.injEq] at h; subst h
              obtain ⟨arp, ndState, upLen, notices⟩ := owe_nd_fields how
              exact resCapInv_frame hr2 arp (congrArg nd.Nd.cache ndState) (by rw [upLen]) notices)

end LinkLayerResCap

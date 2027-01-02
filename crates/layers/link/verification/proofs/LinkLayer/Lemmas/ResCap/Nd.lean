import LinkLayer.Effect.Discovery.TimersWalk
import LinkLayer.Effect.Discovery.Unsendable6
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Inv.State.Unheld
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.TimerRow
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersLoop2
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.NeighbourTimer
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Constants

/-! # Pure `ResolutionCapacity` Preservation Across Native `Link` Operations -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdWire LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerResCap

variable {lm : _root_.Link.Calls.LinkMemory}

set_option hygiene false in
/-- Read past what `apply6` works out of the row before it settles its times. -/
local macro "read_row_fields" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨reach, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h))

/-- Forgetting a row keeps the capacity invariant. -/
private theorem forget6_resCapInv {s s' : lm.State} {place : Usize} (hr : ResCapInv s)
    (run : discovery.Link.forget6 lm.mem s place = ok s') : ResCapInv s' := by
  obtain ⟨_, read, cache, kept⟩ := forget6_fields run
  have ups : s'.owed_up.val.length = s.owed_up.val.length := by rw [kept.owed_up]
  refine ⟨hr.1.replace_nd read kept.neighbours cache ?_ ups, cacheNodup_set_zero hr.2.1 cache,
    hr.2.2.replace_nd kept.neighbours cache ups kept.upward_notices⟩
  rw [kept.owed_up_len]; simp [isPendingNd, LinkEffect.no_neighbour6_eq]

/-- General capacity + `CacheNodup` preservation for `apply6` when `actions.queued ≠ .Unreachable`.
- Either every new `.Incomplete` entry already has a pending cache row for `addr` (capacity preserved directly),
- Or the call keeps the router set and there is space for one new pending ND row. -/
theorem apply6_resCapInv {s s' : lm.State} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {conf : discovery.Confirmed}
    (hr : ResCapInv s)
    (hno_unreach : actions.queued ≠ .Unreachable)
    (hroom : (∀ en, after = some en → en.reach = .Incomplete →
        ∃ j < s.nd.cache.val.length, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
      (actions.routers = .Keep ∧ s.owed_up_len.val + pendingArpCount s + pendingNdCount s < s.owed_up.val.length))
    (h : discovery.Link.apply6 lm.mem s now addr after actions conf = ok s') :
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
      ∃ j < s1.nd.cache.val.length, ∃ nb, s1.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
    s1.owed_up_len.val + pendingArpCount s1 + pendingNdCount s1 < s1.owed_up.val.length := by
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
    by_cases hlt : pl < s1.nd.cache.to_slice.len
    · rw [ite_eq_left hlt] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split at h
      · cases Library.ok_inj h; exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
      · obtain ⟨_, -, -, kept⟩ := forget6_fields h
        exact ⟨forget6_resCapInv hr1 h, kept.neighbours.trans arpAfterRouter, by rw [kept.owed_len, owedLenAfterRouter]⟩
    · rw [ite_eq_right hlt, ok.injEq] at h; subst h
      exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
  | some en =>
    dsimp only at h
    rw [cache_len_eq, Std.bind_ok] at h
    by_cases hpl8 : pl = s1.nd.cache.to_slice.len
    · rw [ite_eq_left hpl8] at h
      obtain ⟨claim, -, h⟩ := result_bind_eq_ok h
      obtain ⟨v, victim_post⟩ := victim_spec s1.nd claim
      have hv := victim_post.run
      rw [hv, Std.bind_ok] at h
      by_cases hv8 : v = s1.nd.cache.to_slice.len
      · rw [ite_eq_left hv8, ok.injEq] at h; subst h
        exact ⟨hr1, arpAfterRouter, by rw [owedLenAfterRouter]⟩
      · rw [ite_eq_right hv8] at h
        simp only [link_places, Std.bind_ok] at h
        obtain ⟨ev, hev, h⟩ := result_bind_eq_ok h
        obtain ⟨hvlt, hread_v⟩ := cache_index_bounds s1.nd.cache v ev hev
        have hfin_fresh : ∀ (s3 : lm.State) (p_in : nd.Neighbour6),
            discovery.Link.finish_apply6 lm.mem s3 now v p_in = ok s' →
            s3.neighbours = s1.neighbours →
            s3.nd.cache = s1.nd.cache →
            s3.owed_len = s1.owed_len →
            s3.upward_notices = s1.upward_notices →
            s3.owed_up.val.length = s1.owed_up.val.length →
            s3.owed_up_len.val = s1.owed_up_len.val +
              (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) →
            p_in.address = addr →
            p_in.entry = en →
            ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.owed_len.val ≤ s.owed_len.val := by
          intro s3 p_in htail hs3_n hs3_c hs3_ow hs3_un hs3_sz hs3_up hp_a hp_e
          obtain ⟨kept, hs'ow, hv8lt, hc_val⟩ := finish_apply6_cache_update htail
          have hs'n := kept.neighbours
          have hs'up := kept.owed_up_len
          have hs'unot := kept.upward_notices
          have hs'sz : s'.owed_up.val.length = s1.owed_up.val.length := by rw [kept.owed_up, hs3_sz]
          have hc_val' : s'.nd.cache.val = s1.nd.cache.val.set v.val p_in := by rw [hc_val, hs3_c]
          have hnodup'' : CacheNodup s' := by
            by_cases hnz : addr = 0#u128
            · intro i j hi hj hne_ij a b ha hb haz hbz
              rw [hc_val', List.length_set] at hi hj
              rw [hc_val'] at ha hb
              by_cases hi' : i = v.val
              · subst hi'; rw [List.getElem?_set_self hi, Option.some.injEq] at ha
                subst ha; exact absurd (hp_a.trans hnz) haz
              · by_cases hj' : j = v.val
                · subst hj'; rw [List.getElem?_set_self hj, Option.some.injEq] at hb
                  subst hb; exact absurd (hp_a.trans hnz) hbz
                · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
                  rw [List.getElem?_set_ne (Ne.symm hj')] at hb
                  exact hr1.2.1 i j hi hj hne_ij a b ha hb haz hbz
            · exact cacheNodup_set_fresh hr1.2.1 hc_val' (fun k hk8 _ nb hnb => hp_a ▸ hpl_ge hnz k (by rw [hpl8, cache_slice_len]; exact hk8) nb hnb)
          have hcap' : ResolutionCapacity s' := by
            by_cases hinc : en.reach = .Incomplete
            · rcases hroom1 with h1 | h2
              · obtain ⟨j, hj, nb, hnb_r, hnb_p, hnb_a⟩ := h1 en rfl hinc
                have hnz : addr ≠ 0#u128 := by
                  unfold isPendingNd at hnb_p; simp only [Bool.and_eq_true, bne_iff_ne] at hnb_p
                  rw [← hnb_a]; exact hnb_p.1.1
                exfalso; exact hpl_ge hnz j (by rw [hpl8, cache_slice_len]; exact hj) nb hnb_r hnb_a
              · unfold ResolutionCapacity pendingArpCount pendingNdCount
                rw [hs'up, hs3_up, hs'n, hs3_n, hc_val', hs'sz]
                have hparts : s1.nd.cache.val = s1.nd.cache.val.take v.val ++ ev :: s1.nd.cache.val.drop (v.val + 1) := by
                  have hget : s1.nd.cache.val[v.val]'hvlt = ev := by
                    have := List.getElem?_eq_getElem hvlt; rw [hread_v, Option.some.injEq] at this; exact this.symm
                  conv_lhs => rw [← List.take_append_drop v.val s1.nd.cache.val, List.drop_eq_getElem_cons hvlt, hget]
                have htake : (s1.nd.cache.val.take v.val).length = v.val := by
                  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hvlt)]
                have hupd : s1.nd.cache.val.set v.val p_in =
                    s1.nd.cache.val.take v.val ++ p_in :: s1.nd.cache.val.drop (v.val + 1) := by
                  conv_lhs => rw [hparts, List.set_append, htake, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
                have hcnt_rel : (s1.nd.cache.val.set v.val p_in).countP isPendingNd + (if isPendingNd ev then 1 else 0) =
                    s1.nd.cache.val.countP isPendingNd + (if isPendingNd p_in then 1 else 0) := by
                  rw [hupd]; conv_rhs => rw [hparts]
                  simp only [List.countP_append, List.countP_cons]
                  cases isPendingNd ev <;> cases isPendingNd p_in <;> simp <;> omega
                have hev_delta : (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) =
                    if isPendingNd ev then 1 else 0 := by
                  unfold isPendingNd
                  by_cases hnz : ev.address ≠ 0#u128
                  · cases ev.entry.reach <;> cases ev.failed <;> simp [hnz]
                  · simp [hnz]
                rw [hev_delta]
                change s1.owed_up_len.val + (if isPendingNd ev = true then 1 else 0) + pendingArpCount s1 +
                  (s1.nd.cache.val.set v.val p_in).countP isPendingNd ≤ s1.owed_up.val.length
                unfold pendingNdCount at h2
                cases hev_p : isPendingNd ev <;> cases hp'_p : isPendingNd p_in <;> simp [hev_p, hp'_p] at hcnt_rel ⊢ <;> omega
            · refine hr1.1.replace_nd hread_v (hs'n.trans hs3_n) hc_val' ?_ hs'sz
              have hnp : isPendingNd p_in = false := by
                unfold isPendingNd; rw [hp_e]
                cases hrch : en.reach <;> simp [hrch] at hinc ⊢
              have hev_delta : (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) =
                  if isPendingNd ev then 1 else 0 := by
                unfold isPendingNd
                by_cases hnz : ev.address ≠ 0#u128
                · cases ev.entry.reach <;> cases ev.failed <;> simp [hnz]
                · simp [hnz]
              rw [hs'up, hs3_up, hev_delta, hnp]
              cases isPendingNd ev <;> simp
          exact ⟨⟨hcap', hnodup'', hr1.2.2.replace_nd (hs'n.trans hs3_n) hc_val' hs'sz (hs'unot.trans hs3_un)⟩,
            hs'n.trans (hs3_n.trans arpAfterRouter),
            by rw [hs3_ow, owedLenAfterRouter] at hs'ow; exact hs'ow⟩
        obtain ⟨same, -, h⟩ := result_bind_eq_ok h
        by_cases hcond : ((pl = s1.nd.cache.to_slice.len) && (ev.address != 0#u128)) = true
        · rw [ite_eq_left hcond] at h
          have hev_nz : ev.address ≠ 0#u128 := by
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond; exact hcond.2
          obtain ⟨⟨b2, s2⟩, hgu, h⟩ := result_bind_eq_ok h
          obtain ⟨evictArp, evictNd, evictOwedLen, evictNotices, refusedUnchanged, acceptedNotice, evictPlaces⟩ :=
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
            have hs3_sz : s3.owed_up.val.length = s1.owed_up.val.length := by
              rw [note_ns_evicted_spec, ok.injEq] at hne; rw [← hne]; exact evictPlaces
            have hs3_up : s3.owed_up_len.val = s1.owed_up_len.val +
                (if ev.address ≠ 0#u128 then match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0 else 0) := by
              rw [noteUpLen, acceptedNotice rfl, ite_eq_left hev_nz]
              rfl
            obtain ⟨⟨_, _⟩, spaced, h⟩ := result_bind_eq_ok h
            rw [ite_eq_left hpl8, unheld_asked_eq, Std.bind_ok] at spaced
            obtain rfl := (Prod.mk.inj (Library.ok_inj spaced)).1
            simp only [uncurry_apply_pair] at h
            read_row_fields
            obtain ⟨⟨stamped, _, _, _⟩, stamp, hfin⟩ := result_bind_eq_ok h
            obtain rfl : stamped = s3 := by
              split at stamp
              · obtain ⟨_, -, stamp⟩ := result_bind_eq_ok stamp
                obtain ⟨_, -, stamp⟩ := result_bind_eq_ok stamp
                obtain ⟨⟨next, _⟩, timer, stamp⟩ := result_bind_eq_ok stamp
                refine (congrArg Prod.fst (Library.ok_inj stamp)).symm.trans ?_
                cases reach <;> simp only [lift, Std.bind_ok] at timer
                all_goals first
                  | exact (Prod.mk.inj (Library.ok_inj timer)).1.symm
                  | obtain ⟨_, -, timer⟩ := result_bind_eq_ok timer
                    exact (Prod.mk.inj (Library.ok_inj timer)).1.symm
              · exact (congrArg Prod.fst (Library.ok_inj stamp)).symm
            exact hfin_fresh _ _ hfin (noteArp.trans evictArp) (noteCache.trans (congrArg nd.Nd.cache evictNd))
              (noteOwedLen.trans evictOwedLen) hs3_un hs3_sz hs3_up rfl rfl
        · rw [ite_eq_right hcond] at h
          have hev_z : ev.address = 0#u128 := by
            simp only [hpl8, decide_true, Bool.true_and, bne_iff_ne, not_not] at hcond
            exact hcond
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          read_row_fields
          obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h
          exact hfin_fresh _ _ h rfl rfl rfl rfl rfl (by simp [hev_z]) rfl rfl
    · rw [ite_eq_right hpl8] at h
      have hpl_lt8 : pl.val < s1.nd.cache.val.length := by
        have : pl.val ≠ s1.nd.cache.val.length := fun e => hpl8 (UScalar.eq_of_val_eq (by rw [e, cache_slice_len]))
        omega
      obtain ⟨haddr_nz, nb0, hread0, hnb0_a⟩ := hpl_lt hpl_lt8
      simp only [link_places, Std.bind_ok] at h
      obtain ⟨cur, hcur, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hread_cur⟩ := cache_index_bounds s1.nd.cache pl cur hcur
      have hcur_eq : cur = nb0 := by rw [hread0, Option.some.injEq] at hread_cur; exact hread_cur.symm
      subst cur
      obtain ⟨same, -, h⟩ := result_bind_eq_ok h
      have hcond_f : ((pl = s1.nd.cache.to_slice.len) && (nb0.address != 0#u128)) = false := by simp [hpl8]
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      read_row_fields
      obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨kept, hs'ow, _, written⟩ := finish_apply6_cache_update h
      obtain ⟨p', hc_val, hp'_a, entry⟩ : ∃ p' : nd.Neighbour6,
          s'.nd.cache.val = s1.nd.cache.val.set pl.val p' ∧ p'.address = addr ∧ p'.entry = en :=
        ⟨_, written, rfl, rfl⟩
      have hs'n := kept.neighbours
      have hs'up := kept.owed_up_len
      have hs'unot := kept.upward_notices
      have hs'sz : s'.owed_up.val.length = s1.owed_up.val.length := by rw [kept.owed_up]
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
            refine hr1.1.replace_nd hread0 hs'n hc_val ?_ hs'sz
            rw [hs'up, hnb_p]; cases isPendingNd p' <;> simp
          · unfold ResolutionCapacity pendingArpCount pendingNdCount
            rw [hs'up, hs'n, hc_val, hs'sz]
            have hle1 := countP_set_le_add_one isPendingNd s1.nd.cache.val pl.val p' hpl_lt8
            change s1.owed_up_len.val + pendingArpCount s1 + (s1.nd.cache.val.set pl.val p').countP isPendingNd ≤ s1.owed_up.val.length
            unfold pendingNdCount at h2; omega
        · refine hr1.1.replace_nd hread0 hs'n hc_val ?_ hs'sz
          have hnp : isPendingNd p' = false := by
            unfold isPendingNd; rw [entry]
            cases hrch : en.reach <;> simp [hrch] at hinc ⊢
          rw [hs'up, hnp]; simp
      exact ⟨⟨hcap', hnodup', hr1.2.2.replace_nd hs'n hc_val hs'sz hs'unot⟩, hs'n.trans arpAfterRouter,
        by rw [owedLenAfterRouter] at hs'ow; exact hs'ow⟩

/-! ## Section 3: `neighbour_timer`, `timers`, `resolve6_now`, `resolve6`, `prune_owed` -/

theorem neighbour_timer_preserves_resCapInv {s s' : lm.State} {now : U64}
    {j : Nat} {n n0 : nd.Neighbour6}
    (hr : ResCapInv s) (hj : j < s.nd.cache.val.length) (hread : s.nd.cache.val[j]? = some n0)
    (haddr : n.address = n0.address) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = n0.failed) (hreach : n.entry.reach = n0.entry.reach)
    (h : discovery.Link.neighbour_timer lm.mem s now n = ok s') :
    ResCapInv s' := by
  cases hnf : n.failed with
  | true =>
    rcases LinkEffect.neighbour_timer_applies h with rfl | ⟨-, _, -, forgotten⟩ | ⟨live, -⟩
    · exact hr
    · exact forget6_resCapInv hr forgotten
    · simp [hnf] at live
  | false =>
    unfold discovery.Link.neighbour_timer at h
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

theorem unsendable6_preserves_resCapInv {s s' : lm.State} {now : U64} {place : Usize} {row : nd.Neighbour6}
    (hr : ResCapInv s) (read : s.nd.cache.val[place.val]? = some row)
    (wanted : row.want_ns ≠ .Nothing → row.address ≠ 0#u128)
    (h : discovery.Link.unsendable6 lm.mem s now place = ok s') : ResCapInv s' := by
  obtain ⟨_, there, run⟩ := LinkEffect.unsendable6_run h
  obtain rfl := Option.some.inj (read.symm.trans there)
  cases run with
  | stays _ | full _ _ => exact hr
  | ends unsendable giveUp forget =>
    have held := wanted unsendable.wants
    obtain ⟨arp, nds, -, notices, -, told, places⟩ := no_source_place_fields giveUp
    obtain ⟨_, -, cache, keeps⟩ := forget6_fields forget
    rw [nds] at cache
    have ups : s'.owed_up.val.length = s.owed_up.val.length := by rw [keeps.owed_up, places]
    refine ⟨hr.1.replace_nd read (keeps.neighbours.trans arp) cache ?_ ups, cacheNodup_set_zero hr.2.1 cache,
      hr.2.2.replace_nd (keeps.neighbours.trans arp) cache ups (keeps.upward_notices.trans notices)⟩
    rw [keeps.owed_up_len, told rfl]
    unfold isPendingNd
    cases row.entry.reach <;> cases row.failed <;> simp [nd.NO_NEIGHBOUR6, held]

theorem timers_preserves_resCapInv {s s' : lm.State} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.timers lm.mem s now = ok s') :
    ResCapInv s' := by
  have walk := LinkLayerArp.timers_walk h
  clear h
  induction walk with
  | refl => exact hr
  | tail _ step kept =>
    cases step with
    | dad _ _ _ run => exact (dad_timer_preserves_resCapInv run kept).1
    | neighbour read held timer run =>
      rcases timer with rfl | ⟨-, timer⟩
      · exact unsendable6_preserves_resCapInv kept read (fun _ => held) run
      · obtain ⟨new, there, held'⟩ := LinkLayerNdCore.neighbour_timer_row kept.2.1 read held timer
        have inside := (List.getElem?_eq_some_iff.mp read).1
        refine unsendable6_preserves_resCapInv
          (neighbour_timer_preserves_resCapInv kept (by simpa using inside) read rfl held rfl rfl timer) there ?_ run
        rcases held' with same | rfl
        · exact fun _ => same ▸ held
        · exact fun wants => (wants (by simp [nd.NO_NEIGHBOUR6])).elim
    | router _ _ _ _ drop run =>
      have cache := drop_router_cache drop
      exact routers_changed_preserves_resCapInv run (resCapInv_frame kept rfl cache (le_refl _))
    | due _ => exact resCapInv_frame kept rfl rfl (le_refl _)

private theorem resolve6_now_preserves_resCapInv {s s' : lm.State} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6_now lm.mem s now addr = ok s') :
    ResCapInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  cases (LinkEffect.resolve6_now_effect lm.mem s now addr s').mp h with
  | stays _ => exact ⟨hr, le_refl _⟩
  | asks allowed _ _ _ _ run =>
    have credit := allowed.credit
    rw [has_resolution_credit_spec s true (resCapInv_owed_up_len_le hr) hr.2.2, ok.injEq,
      decide_eq_true_eq] at credit
    have kept := apply6_resCapInv hr (by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq])
      (Or.inr ⟨by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq],
        by omega⟩) run
    exact ⟨kept.1, kept.2.2⟩

theorem resolve6_preserves_resCapInv {s s' : lm.State} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6 lm.mem s now addr = ok s') :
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

theorem prune_owed_preserves_resCapInv {s s' : lm.State} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.prune_owed lm.mem s now = ok s') :
    ResCapInv s' := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := by
    split_ifs at hs1
    · exact timers_preserves_resCapInv hr hs1
    · rw [ok.injEq] at hs1; subst hs1; exact hr
  have frame := expire_anycast_owed_fields h
  exact resCapInv_frame hr1 frame.1 (congrArg nd.Nd.cache frame.2.1)
    (by rw [frame.2.2.1]) frame.2.2.2.1 (by rw [frame.2.2.2.2])

/-! ## Section 4: ND Receive (`discovery`) and ARP (`learn`, `arp`, `arp_frame`) -/

theorem entry_some_pending {s : lm.State} {addr : U128} {b : nd.Entry}
    (h : nd.Nd.entry lm.mem s.nd addr = ok (some b)) (hinc : b.reach = .Incomplete) :
    ∃ j < s.nd.cache.val.length, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr := by
  obtain ⟨oe, hoe, hsome, -⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
  rw [h, ok.injEq] at hoe; subst hoe
  obtain ⟨hnz, j, hj, nb, hread, haddr, hen, hnf⟩ := hsome b rfl
  refine ⟨j, hj, nb, hread, ?_, haddr⟩
  unfold isPendingNd; rw [haddr, hnf, hen, hinc]; simp [hnz]

theorem advertised_preserves_resCapInv {s s' : lm.State} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.advertised lm.mem s now target flags tlla = ok s') :
    ResCapInv s' := by
  have hna : ∀ (r sol ov : Bool) (hcf : Result discovery.Confirmed) (happly : (do
      let before ← nd.Nd.entry lm.mem s.nd target
      let (after1, actions) ← nd.na_update r sol ov tlla before
      let confirmed ← hcf
      discovery.Link.apply6 lm.mem s now target after1 actions confirmed) = ok s'), ResCapInv s' := by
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

theorem solicited_preserves_resCapInv {s s' : lm.State} {now : U64}
    {env : ndwire.Envelope} {target : U128} {read : ndwire.Read}
    (hr : ResCapInv s) (h : discovery.Link.solicited lm.mem s now env target read = ok s') :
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
          cases (LinkEffect.admit_solicited_effect lm.mem _ _ b_adm s1).mp hadm with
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
              obtain ⟨arp, ndState, upLen, notices, ups⟩ := owe_nd_fields how
              exact resCapInv_frame hr2 arp (congrArg nd.Nd.cache ndState) (by rw [upLen]) notices (by rw [ups]))

end LinkLayerResCap

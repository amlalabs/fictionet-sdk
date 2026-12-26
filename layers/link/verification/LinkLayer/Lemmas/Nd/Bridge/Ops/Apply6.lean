import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Effect.Discovery.RemoveRouter
import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Effect.Discovery.TimersLoop1
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Ops.PassRouterKeeps
import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Constants
import LinkLayer.Effect.QueueUp

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer

private theorem fail_resolution6_not_expired {s s' : ArrayLink} {now : U64} {address : U128}
    (hnz : address ≠ 0#u128)
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    (s'.nd.cache = s.nd.cache ∨
      ∃ p < 8, (∀ j < 8, j ≠ p → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∃ nb0, s.nd.cache.val[p]? = some nb0 ∧ nb0.address ≠ 0#u128) ∧
        ∃ nb', s'.nd.cache.val[p]? = some nb' ∧ nb'.failed = true) := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨slot, slotRead, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨ndBefore, resolution⟩, hread, h⟩ := result_bind_eq_ok h
  have readNd : ndBefore = s.nd := by
    split at hread
    · obtain ⟨_, _, hread⟩ := result_bind_eq_ok hread
      obtain ⟨_, _, hread⟩ := result_bind_eq_ok hread
      exact (congrArg Prod.fst (Library.ok_inj hread)).symm
    · exact (congrArg Prod.fst (Library.ok_inj hread)).symm
  simp only [uncurry_apply_pair, readNd] at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨b, s1⟩, howe, h⟩ := result_bind_eq_ok h
  have ho := queue_up_preserves_nd_now howe
  cases b with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    exact ⟨ho.2.1, by rw [ho.1], Or.inl (by rw [ho.1])⟩
  | true =>
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨s2, hdrop, h⟩ := result_bind_eq_ok h
    have hd := drop_owed_na_to_preserves_nd_now hdrop
    obtain ⟨pl, place_post⟩ := place_spec s2.nd address
    have hpl := place_post.run
    have hpl_le := place_post.idx_le
    have hpl_lt := place_post.found
    have slotEq : slot = pl := by
      rw [hd.1, ho.1, slotRead] at hpl
      exact Library.ok_inj hpl
    subst slot
    rw [cache_len_eq, Std.bind_ok] at h
    obtain ⟨s3, h3, hpass⟩ := result_bind_eq_ok h
    have keeps := pass_router_keeps_cache hpass
    by_cases hlt : pl < 8#usize
    · rw [ite_eq_left hlt] at h3
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h3
      obtain ⟨dl, -, h⟩ := result_bind_eq_ok h
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s2.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hlt))
      rw [hidx_mut, Std.bind_ok, uncurry_apply_pair, schedule_spec, ok.injEq] at h; subst h
      let nb1 : nd.Neighbour6 := { entry with deadline := dl, failed := true }
      have hc_val : (arrayMutBack s2.nd.cache (back_mut nb1)).val = s2.nd.cache.val.set pl.val nb1 := by
        have hb : (back_mut nb1).val = s2.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val s2.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
      obtain ⟨_, nb0, hnb0_get, hnb0_a⟩ := hpl_lt hlt
      refine ⟨keeps.1.trans (hd.2.1.trans ho.2.1),
        keeps.2.1.trans (by change s2.nd.retrans_ms = _; rw [hd.1, ho.1]), Or.inr ⟨pl.val, hlt, ?_, ?_, nb1, ?_, rfl⟩⟩
      · intro j hj8 hne
        rw [keeps.2.2]
        change (arrayMutBack s2.nd.cache (back_mut nb1)).val[j]? = _
        rw [hc_val, List.getElem?_set_ne (Ne.symm hne), hd.1, ho.1]
      · exact ⟨nb0, by rw [hd.1, ho.1] at hnb0_get; exact hnb0_get, hnb0_a ▸ hnz⟩
      · rw [keeps.2.2]
        change (arrayMutBack s2.nd.cache (back_mut nb1)).val[pl.val]? = some nb1
        rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hlt)]
    · rw [ite_eq_right hlt, ok.injEq] at h3; subst h3
      exact ⟨keeps.1.trans (hd.2.1.trans ho.2.1), keeps.2.1.trans (by rw [hd.1, ho.1]),
        Or.inl (keeps.2.2.trans (by rw [hd.1, ho.1]))⟩

private theorem apply6_none_makes_hole {s s' : ArrayLink} {now : U64} {address : U128}
    {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hnu : actions.queued ≠ .Unreachable)
    (hin : ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = address)
    (h : discovery.Link.apply6 Mem s now address none actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ HasHole s'.nd.cache := by
  cases (LinkEffect.apply6_effect Mem s now address none actions confirmed s').mp h with
  | unreachable _ bad _ => exact (hnu bad).elim
  | @kept s1 pl len settle rest =>
    have hpre : s1.nd.cache = s.nd.cache ∧ s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.now = s.now := by
      cases settle.routers with
      | keep _ => exact ⟨rfl, rfl, rfl⟩
      | remove _ run =>
        have kept := LinkEffect.remove_router_keeps_parts Mem run
        exact ⟨kept.nd_cache, kept.nd_retrans_ms, kept.now⟩
    have lenEq : len = 8#usize := Library.ok_inj (settle.size.symm.trans (cache_len_eq s1.nd))
    subst len
    obtain ⟨place, known⟩ := place_spec s1.nd address
    have same : place = pl := Library.ok_inj (known.run.symm.trans settle.place)
    subst place
    have hpl_lt : pl < 8#usize := by
      by_contra hge
      have hpl8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hge; have := known.idx_le; omega
      obtain ⟨k, hk8, nb, hnb, hnba⟩ := hin
      exact known.no_dup hnz k (by omega) nb (hpre.1.symm ▸ hnb) hnba
    cases rest with
    | absent missing => exact (missing hpl_lt).elim
    | forget found forgotten =>
      obtain ⟨_, _, emptied, kept⟩ := LinkLayerResCap.forget6_fields forgotten
      refine ⟨kept.now.trans hpre.2.2, kept.nd_retrans_ms.trans hpre.2.1, pl.val, found,
        nd.NO_NEIGHBOUR6, ?_, by simp [LinkEffect.no_neighbour6_eq]⟩
      rw [emptied, List.getElem?_set_self (by rw [cache_len_8]; exact found)]

private theorem apply6_existing_not_expired_gen {s s' : ArrayLink} {now : U64} {address : U128}
    {en : nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hnu : actions.queued ≠ .Unreachable) (hrr : actions.routers = .Keep)
    (hin : ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = address)
    (unchanged : en.reach = .Incomplete → ∀ i row, nd.Nd.place Mem s.nd address = ok i →
      s.nd.cache.val[i.val]? = some row → 0 < s.nd.retrans_ms.val → ¬ HasHole s.nd.cache → NotExpiredProbe now s.nd.retrans_ms row)
    (hgood : en.reach ≠ .Probe ∨ actions.solicit = .Unicast)
    (h : discovery.Link.apply6 Mem s now address (some en) actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    ∃ p < 8,
      (∀ j < 8, j ≠ p → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (∃ nb0, s.nd.cache.val[p]? = some nb0 ∧ nb0.address ≠ 0#u128) ∧
      ∃ nb', s'.nd.cache.val[p]? = some nb' ∧ (0 < s.nd.retrans_ms.val → ¬ HasHole s.nd.cache → NotExpiredProbe now s.nd.retrans_ms nb') := by
  cases (LinkEffect.apply6_effect Mem s now address (some en) actions confirmed s').mp h with
  | unreachable _ bad _ => exact (hnu bad).elim
  | @kept s1 pl len settle rest =>
    have state := settle.routers.eq_of_keep hrr
    subst s1
    have lenEq : len = 8#usize := Library.ok_inj (settle.size.symm.trans (cache_len_eq s.nd))
    subst len
    obtain ⟨place, known⟩ := place_spec s.nd address
    have same : place = pl := Library.ok_inj (known.run.symm.trans settle.place)
    subst place
    have within : pl.val < 8 := by
      obtain ⟨i, ib, row, read, addr⟩ := hin
      by_contra outside
      exact known.no_dup hnz i (by omega) row read addr
    obtain ⟨_, before, beforeRead, beforeAddr⟩ := known.found within
    have present : ∃ row, s.nd.cache.val[pl.val]? = some row ∧ row.address ≠ 0#u128 :=
      ⟨before, beforeRead, beforeAddr ▸ hnz⟩
    have found : pl ≠ 8#usize := fun equal => by
      rw [equal] at within
      exact (Nat.lt_irrefl 8) within
    cases rest with
    | full missing _ _ => exact (found missing).elim
    | exhaustedFresh missing _ _ _ _ _ _ _ => exact (found missing).elim
    | evictRefused missing _ _ _ _ _ _ _ _ _ => exact (found missing).elim
    | fresh missing _ _ _ _ => exact (found missing).elim
    | @exhaustedUpdate _ sl old same _ _ _ _ exhausted =>
      have incomplete : en.reach = .Incomplete := by
        by_contra different
        have allowed := (LinkEffect.apply6Exhausted_eq_false s.resolution_serial en.reach
          (LinkEffect.apply6Moved false old same)).2 (fun equal => (different equal).elim)
        rw [allowed] at exhausted
        cases exhausted
      exact ⟨rfl, rfl, pl.val, within, fun _ _ _ => rfl, present, before, beforeRead,
        unchanged incomplete pl before settle.place beforeRead⟩
    | update _ place =>
      have resolvedState := LinkEffect.resolution_for_state _ place.allocation
      rw [place.evict.eq_of_held] at resolvedState
      have post := LinkLayerResCap.finish_apply6_cache_update place.finish
      have cache := congrArg (fun j : ArrayLink => j.nd.cache) resolvedState
      have oldClock := congrArg (fun j : ArrayLink => j.now) resolvedState
      have oldRetrans := congrArg (fun j : ArrayLink => j.nd.retrans_ms) resolvedState
      refine ⟨post.keeps.now.trans oldClock, post.keeps.nd_retrans_ms.trans oldRetrans,
        pl.val, within, fun j _ neq => ?_, present, _,
        by rw [post.cache_set, List.getElem?_set_self (by rw [cache_len_8]; exact post.at_lt)], ?_⟩
      · rw [post.cache_set, List.getElem?_set_ne (Ne.symm neq), cache]
      · intro _ _ _ _ probe quiet _
        rcases hgood with notProbe | unicast
        · exact (notProbe probe).elim
        · rw [unicast] at quiet
          simp only [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, ↓reduceIte] at quiet
          cases quiet

theorem timers_loop0_preserves_cache_now :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (at' : Usize),
      at'.val ≤ x.nd.own_len.val → x.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem x now at' = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd.own, y.nd.own_len, y.nd.cache, y.nd.routers, y.nd.base_reachable_ms,
         y.nd.reachable_ms, y.nd.retrans_ms, y.nd.cur_hop_limit, y.nd.link_mtu,
         y.nd.dad_transmits, y.nd.solicitations, y.nd.solicit_at,
         y.nd.random, y.nd.nonces, y.nd.generation, y.nd.router_told, y.nd.router_next, y.nd.dests, y.nd.enabled, y.nd.enabled_at,
         y.nd.rs_delay, y.nd.last_rs, y.nd.ns_unheld, y.nd.dest_next,
         y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      y.nd.cache = x.nd.cache ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧ y.now = x.now := by
  intro m; induction m with
  | zero =>
    intro x y now at' hle hm hl
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (show ¬ (at' < x.nd.own_len) by scalar_tac), ok.injEq] at hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨cache, retransmit, clock⟩ :
        x.nd.cache = y.nd.cache ∧ x.nd.retrans_ms = y.nd.retrans_ms ∧ x.now = y.now := by
      tauto
    exact ⟨cache.symm, retransmit.symm, clock.symm⟩
  | succ m ih =>
    intro x y now at' hle hm hl
    have hlt : at' < x.nd.own_len := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
    have hx1_p : x1.nd.cache = x.nd.cache ∧ x1.nd.retrans_ms = x.nd.retrans_ms ∧ x1.now = x.now ∧ x1.nd.own_len = x.nd.own_len := by
      split_ifs at hx1
      · obtain ⟨_, -, ran⟩ := LinkEffect.dad_timer_run hx1
        cases ran with
        | waits => exact ⟨rfl, rfl, rfl, rfl⟩
        | ends _ owe =>
          obtain ⟨nd, now, -⟩ := owe_up_preserves_nd_now owe
          exact ⟨congrArg (·.cache) nd, congrArg (·.retrans_ms) nd, now, congrArg (·.own_len) nd⟩
      · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨at1, hat1, hl⟩ := result_bind_eq_ok hl
    have hat1v : at1.val = at'.val + 1 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hr, ok.injEq] at hat1; subst hat1; simpa using hrv
    have hrec := ih x1 y now at1 (by rw [hx1_p.2.2.2]; omega) (by rw [hx1_p.2.2.2]; omega) hl
    exact ⟨hrec.1.trans hx1_p.1, hrec.2.1.trans hx1_p.2.1, hrec.2.2.trans hx1_p.2.2.1⟩

theorem timers_loop1_no_expired :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (0 < x.nd.retrans_ms.val →
        HasHole x.nd.cache ∨ ∀ j < pl.val, ∀ n, x.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) →
      discovery.Link.timers_loop1 Mem x now pl = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧
      (0 < x.nd.retrans_ms.val →
        HasHole y.nd.cache ∨ ∀ j < 8, ∀ n, y.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) := by
  intro m; induction m with
  | zero =>
    intro x y now pl hle hm hinv hl
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hl
    have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this
    have hpl8 : pl.val = 8 := by omega
    refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun h j hj => h j (by omega))⟩
  | succ m ih =>
    intro x y now pl hle hm hinv hl
    have hpl8 : pl.val < 8 := by omega
    have hlt_pl : pl < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
    have hn_get : x.nd.cache.val[pl.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt_pl,
      mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hl
    obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
    rw [hpl1, Std.bind_ok] at hl
    have hrow : LinkEffect.rowTimers x now pl n = ok x1 := by
      unfold LinkEffect.rowTimers
      by_cases held : n.address = 0#u128
      · simpa [held] using hx1
      · have same (asks : nd.Solicit) (is : n.want_ns = asks) : { n with want_ns := asks } = n := by subst is; rfl
        cases wants : n.want_ns <;> (rw [wants] at hx1; simpa [held, same _ wants, uncurry_apply_pair, UScalar.le_equiv] using hx1)
    have hstep : x1.now = x.now ∧ x1.nd.retrans_ms = x.nd.retrans_ms ∧
        (0 < x.nd.retrans_ms.val →
          HasHole x1.nd.cache ∨ ∀ j < pl1.val, ∀ nb, x1.nd.cache.val[j]? = some nb → NotExpiredProbe now x.nd.retrans_ms nb) := by
      unfold LinkEffect.rowTimers at hrow
      by_cases hnz : n.address ≠ 0#u128
      · rw [ite_eq_right hnz] at hrow
        obtain ⟨x0, hx0, huns⟩ := result_bind_eq_ok hrow
        have hx0_post : x0.now = x.now ∧ x0.nd.retrans_ms = x.nd.retrans_ms ∧
            (0 < x.nd.retrans_ms.val →
              HasHole x0.nd.cache ∨ ∀ j < pl1.val, ∀ nb, x0.nd.cache.val[j]? = some nb → NotExpiredProbe now x.nd.retrans_ms nb) := by
          by_cases hrun : n.want_ns = .Nothing ∧ n.deadline.val ≤ now.val
          · rw [ite_eq_left hrun] at hx0
            unfold discovery.Link.neighbour_timer at hx0
            cases hfl : n.failed with
            | true =>
              simp only [hfl, ↓reduceIte] at hx0
              obtain ⟨hnow1, hret1, hhole⟩ := apply6_none_makes_hole hnz (by simp [LinkEffect.no_actions_eq]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ hx0
              exact ⟨hnow1, hret1, fun _ => Or.inl hhole⟩
            | false =>
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hx0
              cases hrc : n.entry.reach with
              | Stale =>
                simp only [hrc, ok.injEq] at hx0; subst hx0
                refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                by_cases hje : j = pl.val
                · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                · exact hprev j (by omega) nb hnb
              | Reachable =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx0
                by_cases hel : n.since.val + x.nd.reachable_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx0
                  obtain ⟨⟨after1, acts⟩, hnud, hx0⟩ := result_bind_eq_ok hx0
                  have hnud_eq : after1 = some { n.entry with reach := .Stale } ∧ acts = nd.NO_ACTIONS := by
                    rw [LinkEffect.nud_step_reachable_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
                    exact ⟨hnud.1.symm, hnud.2.symm⟩
                  rcases hnud_eq with ⟨rfl, rfl⟩
                  simp only [uncurry_apply_pair, LinkEffect.no_actions_eq] at hx0
                  obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                    apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                      (by simp) (Or.inl (by simp)) hx0
                  refine ⟨hnow1, hret1, fun hret => ?_⟩
                  by_cases hole : HasHole x.nd.cache
                  · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                    left; refine ⟨j, hj8, nj, ?_, hj0⟩
                    have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                    rw [hoth j hj8 hne]; exact hnj
                  · have hprev := (hinv hret).resolve_left hole
                    right; intro j hj nb hnb
                    by_cases hjp : j = p
                    · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                    · rw [hoth j (by omega) hjp] at hnb
                      by_cases hjpl : j = pl.val
                      · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                      · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx0; subst hx0
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Delay =>
                have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
                simp only [hrc, elapsed_spec, h5000, Std.bind_ok] at hx0
                by_cases hel : n.since.val + 5000 ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx0
                  obtain ⟨⟨after1, acts⟩, hnud, hx0⟩ := result_bind_eq_ok hx0
                  have hnud_eq : after1 = some { n.entry with reach := .Probe } ∧ acts = { nd.NO_ACTIONS with solicit := .Unicast } := by
                    rw [LinkEffect.nud_step_delay_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
                    exact ⟨hnud.1.symm, hnud.2.symm⟩
                  rcases hnud_eq with ⟨rfl, rfl⟩
                  simp only [uncurry_apply_pair, LinkEffect.no_actions_eq] at hx0
                  obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                    apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                        (by simp) (Or.inr rfl) hx0
                  refine ⟨hnow1, hret1, fun hret => ?_⟩
                  by_cases hole : HasHole x.nd.cache
                  · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                    left; refine ⟨j, hj8, nj, ?_, hj0⟩
                    have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                    rw [hoth j hj8 hne]; exact hnj
                  · have hprev := (hinv hret).resolve_left hole
                    right; intro j hj nb hnb
                    by_cases hjp : j = p
                    · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                    · rw [hoth j (by omega) hjp] at hnb
                      by_cases hjpl : j = pl.val
                      · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                      · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx0; subst hx0
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Incomplete =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx0
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx0
                  by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_resend hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hx0
                    obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                      apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                        (by
                          intro _ index row read slot positive noHole
                          obtain ⟨first, spec⟩ := place_spec x.nd n.address
                          have same := Library.ok_inj (spec.run.symm.trans read)
                          subst first
                          have le : index.val ≤ pl.val := by
                            by_contra later
                            exact spec.no_dup hnz pl.val (by omega) n hn_get rfl
                          by_cases same : index.val = pl.val
                          · rw [same, hn_get, Option.some.injEq] at slot
                            subst row
                            intro _ _ probe
                            rw [hrc] at probe
                            cases probe
                          · exact ((hinv positive).resolve_left noHole) index.val (by omega) row slot)
                        (Or.inl (by rw [hrc]; intro h; cases h)) hx0
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    by_cases hole : HasHole x.nd.cache
                    · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                      left; refine ⟨j, hj8, nj, ?_, hj0⟩
                      have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                      rw [hoth j hj8 hne]; exact hnj
                    · have hprev := (hinv hret).resolve_left hole
                      right; intro j hj nb hnb
                      by_cases hjp : j = p
                      · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                      · rw [hoth j (by omega) hjp] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                        · exact hprev j (by omega) nb hnb
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_unreachable hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair] at hx0
                    unfold discovery.Link.apply6 at hx0
                    simp only [LinkEffect.no_actions_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hx0
                    obtain ⟨hnow1, hret1, hfail_c⟩ := fail_resolution6_not_expired hnz hx0
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    rcases hfail_c with hceq | ⟨p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_fl⟩
                    · rcases hinv hret with hhole | hprev
                      · exact Or.inl (hceq ▸ hhole)
                      · right; intro j hj nb hnb
                        rw [hceq] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                        · exact hprev j (by omega) nb hnb
                    · rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
                      · left; refine ⟨j, hj8, nj, ?_, hj0⟩
                        have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                        rw [hoth j hj8 hne]; exact hnj
                      · right; intro j hj nb hnb
                        by_cases hjp : j = p
                        · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb
                          intro _ hnf; rw [hnb'_fl] at hnf; cases hnf
                        · rw [hoth j (by omega) hjp] at hnb
                          by_cases hjpl : j = pl.val
                          · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                          · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx0; subst hx0
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Probe =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx0
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx0
                  by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
                  · have hsent3 : n.sent.val < 3 := by simpa [LinkEffect.max_unicast_solicit_eq] using hlt3
                    have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hx0
                    obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                      apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                        (fun impossible => by rw [hrc] at impossible; cases impossible) (Or.inr rfl) hx0
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    by_cases hole : HasHole x.nd.cache
                    · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                      left; refine ⟨j, hj8, nj, ?_, hj0⟩
                      have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                      rw [hoth j hj8 hne]; exact hnj
                    · have hprev := (hinv hret).resolve_left hole
                      right; intro j hj nb hnb
                      by_cases hjp : j = p
                      · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                      · rw [hoth j (by omega) hjp] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ _ _ _; exact Or.inl hsent3
                        · exact hprev j (by omega) nb hnb
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hx0
                    obtain ⟨hnow1, hret1, hhole⟩ := apply6_none_makes_hole hnz (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩ hx0
                    exact ⟨hnow1, hret1, fun _ => Or.inl hhole⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx0; subst hx0
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ _ _ _; right; omega
                  · exact hprev j (by omega) nb hnb
          · rw [ite_eq_right hrun, ok.injEq] at hx0; subst hx0
            refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
            by_cases hje : j = pl.val
            · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb
              intro _ _ _ hwn0 hdl
              exact (hrun ⟨hwn0, hdl⟩).elim
            · exact hprev j (by omega) nb hnb
        obtain ⟨_, -, uns⟩ := LinkEffect.unsendable6_run huns
        cases uns with
        | stays _ | full _ _ => exact hx0_post
        | @ends told _ _ giveUp forget =>
          have hgu : told.nd = x0.nd ∧ told.now = x0.now := by
            cases (LinkEffect.give_up_place_effect Mem _ _ _ _).mp giveUp with
            | idle _ => exact ⟨rfl, rfl⟩
            | resolving _ _ _ hq => exact ⟨(queue_up_preserves_nd_now hq).1, (queue_up_preserves_nd_now hq).2.1⟩
          obtain ⟨_, _, emptied, kept⟩ := LinkLayerResCap.forget6_fields forget
          refine ⟨kept.now.trans (hgu.2.trans hx0_post.1),
            (kept.nd_retrans_ms.trans (by rw [hgu.1])).trans hx0_post.2.1, fun _ => Or.inl ?_⟩
          exact ⟨pl.val, hpl8, nd.NO_NEIGHBOUR6,
            by rw [emptied, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)],
            by simp [LinkEffect.no_neighbour6_eq]⟩
      · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
        rw [ite_eq_left hnz_eq, ok.injEq] at hrow; subst hrow
        exact ⟨rfl, rfl, fun _ => Or.inl ⟨pl.val, hpl8, n, hn_get, hnz_eq⟩⟩
    obtain ⟨hnow1, hret1, hinv1⟩ := hstep
    obtain ⟨hnow2, hret2, hfin⟩ := ih x1 y now pl1 (by omega) (by omega) (fun hret => hret1 ▸ hinv1 (hret1 ▸ hret)) hl
    exact ⟨hnow2.trans hnow1, hret2.trans hret1, fun hret => hret1 ▸ hfin (hret1 ▸ hret)⟩

end LinkLayerNdBridge

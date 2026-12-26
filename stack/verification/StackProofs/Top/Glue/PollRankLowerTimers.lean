import StackProofs.Top.Glue.PollRankLowerLink

/-! Same-clock Link emission budget across `apply6`, ND timers, and
owed-frame pruning. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace StackGlue.Poll

/-- **`Link::apply6` never increases `lowerLinkWork`**, across deletions,
in-place updates, empty-slot inserts, and `Claim.Router` evictions. -/
theorem apply6_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now address after actions confirmed = ok s') :
    LinkWorkLe eff s s' := by
  have routersLe {s1 : ArrayLink} (r : LinkEffect.Apply6Routers Mem s address actions.routers s1) :
      LinkWorkLe eff s s1 := by
    cases r with
    | keep => exact LinkWorkLe.refl eff s
    | remove _ run => exact remove_router_work_le eff run
  cases (LinkEffect.apply6_effect Mem s now address after actions confirmed s').mp h with
  | unreachable routers _ fail =>
    exact (routersLe routers).trans (fail_resolution6_work_le eff fail)
  | @kept s1 pl len settle rest =>
    have hR := routersLe settle.routers
    obtain ⟨_, spec⟩ := LinkLayerNdCore.place_spec s1.nd address
    obtain rfl := Library.ok_inj (settle.place.symm.trans spec.run)
    obtain rfl := Library.ok_inj ((LinkLayerNdCore.cache_len_eq s1.nd).symm.trans settle.size)
    have held {row : nd.Neighbour6} (at_ : s1.nd.cache.val[pl.val]? = some row) (inside : pl.val < 8) :
        row.address = address ∧ row.address ≠ 0#u128 := by
      obtain ⟨used, _, read, own⟩ := spec.found inside
      obtain rfl := Option.some.inj (at_.symm.trans read)
      exact ⟨own, own ▸ used⟩
    cases rest with
    | absent _ | full _ _ _ | exhaustedFresh | exhaustedUpdate => exact hR
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp =>
      exact hR.trans (give_up_place_work_le eff giveUp)
    | @forget sl evicted s2 sl2 sl3 back found hslice hrow hnote hborrow hclear =>
      obtain rfl := Library.ok_inj hslice
      have hget := (LinkLayerResCap.slice_index_ok_bounds s1.nd.cache pl evicted hrow).2
      rw [LinkLayerNdCore.note_ns_evicted_spec, ok.injEq] at hnote
      subst hnote
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hborrow)
      obtain ⟨_, hc_val⟩ := LinkLayerResCap.slice_update_ok_bounds s1.nd.cache pl nd.NO_NEIGHBOUR6 sl3 hclear
      refine hR.trans ⟨Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
      unfold nsAtCount
      change LinkLayerTop.asksLeft _ (arrayMutBack s1.nd.cache sl3).val _ ≤ _
      rw [hc_val]
      exact LinkLayerTop.asksLeft_lost whenSpaced_early hget (held hget found).2 (by simp [nd.NO_NEIGHBOUR6])
    | @fresh _ _ v _ before _ _ _ _ _ _ _ _ _ missing _ _ _ place =>
      have rowless : address ≠ 0#u128 → ∀ n ∈ s1.nd.cache.val, n.address ≠ address := fun used n member => by
        obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
        exact spec.no_dup used j (by simpa [missing, LinkLayerNdCore.cache_len_8] using inside) _ (List.getElem?_eq_getElem inside)
      obtain rfl := Library.ok_inj place.slice
      have hget := (LinkLayerResCap.slice_index_ok_bounds s1.nd.cache v before place.row).2
      have state := LinkEffect.resolution_for_state Mem place.allocation
      have spacing := place.spacing
      rw [ite_eq_left rfl, unheld_asked_eq, ok.injEq] at spacing
      cases place.evict with
      | keep spare =>
        have free : before.address = 0#u128 := Classical.not_not.mp fun used => spare ⟨rfl, used⟩
        exact hR.trans (finish_apply6_work_le place.finish state fun p' same spaced =>
          LinkLayerTop.asksLeft_new hget free (same ▸ rowless) (by rw [spaced, same, ← spacing]))
      | @note s1' _ _ held giveUp note =>
        rw [LinkLayerNdCore.note_ns_evicted_spec, ok.injEq] at note
        subst note
        have cache := (LinkLayerResCap.give_up_place_fields giveUp).2.1
        rw [← cache] at hget rowless
        refine (hR.trans (give_up_place_work_le eff giveUp)).trans
          (finish_apply6_work_le place.finish state fun p' same spaced => ?_)
        have zero : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
        have inside := (List.getElem?_eq_some_iff.mp hget).1
        rw [← List.set_set (a := nd.NO_NEIGHBOUR6)]
        refine (LinkLayerTop.asksLeft_new (List.getElem?_set_self inside) zero (fun used n member => ?_)
          (by rw [spaced, same, ← spacing])).trans (LinkLayerTop.asksLeft_lost whenSpaced_early hget held zero)
        rw [same] at used ⊢
        rcases List.mem_or_eq_of_mem_set member with old | rfl
        · exact rowless used n old
        · exact zero ▸ used.symm
    | @update _ _ before _ _ _ _ _ _ _ _ _ found place =>
      obtain rfl := Library.ok_inj place.slice
      have hget := (LinkLayerResCap.slice_index_ok_bounds s1.nd.cache pl before place.row).2
      have spacing := place.spacing
      rw [ite_eq_right Bool.false_ne_true, ok.injEq] at spacing
      have state := LinkEffect.resolution_for_state Mem place.allocation
      cases place.evict with
      | note fresh => cases fresh
      | keep _ =>
        have own := (held hget (lt_of_le_of_ne spec.idx_le fun eight => found (UScalar.eq_of_val_eq eight))).1
        exact hR.trans (finish_apply6_work_le place.finish state fun p' same spaced =>
          LinkLayerTop.asksLeft_same hget (same.trans own.symm) (by rw [spaced, ← spacing]; exact id))

/-! ## Timers and owed-frame pruning -/

theorem neighbour_timer_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.neighbour_timer at h
  split at h
  · exact apply6_work_le eff h
  · cases hr : n.entry.reach <;> rw [hr] at h
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        exact apply6_work_le eff h
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        exact apply6_work_le eff h
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
    · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        exact apply6_work_le eff h
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        exact apply6_work_le eff h
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s

theorem dad_timer_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_timer Mem s now at_ = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.dad_timer at h
  simp only [array_as_ref_eq, Std.bind_ok] at h
  obtain ⟨own, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    rw [ite_eq_left rfl] at h
    simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at h
    obtain ⟨⟨o1, put1⟩, hidx1, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨o2, put2⟩, hidx2, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨gen, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, s1⟩, howe, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases Library.ok_inj h
    have hOwe := owe_up_work_le eff howe
    have hb1 := LinkLayerResCap.slice_index_mut_ok_bounds s.nd.own at_ o1 put1 hidx1
    let arr1 := arrayMutBack s.nd.own (put1 { o1 with state := .Assigned })
    have hb2 := LinkLayerResCap.slice_index_mut_ok_bounds arr1 at_ o2 put2 hidx2
    have hset1 : arr1.val = s.nd.own.val.set at_.val { o1 with state := .Assigned } := hb1.2.2 _
    have hset2 : (arrayMutBack arr1 (put2 { o2 with deadline := core.num.U64.MAX })).val =
        arr1.val.set at_.val { o2 with deadline := core.num.U64.MAX } := hb2.2.2 _
    have ho2 : o2 = { o1 with state := .Assigned } := by
      have hg := hb2.2.1
      rw [hset1, List.getElem?_set_self (by omega)] at hg
      exact (Option.some.injEq _ _).mp hg.symm
    have hfinal : (arrayMutBack arr1 (put2 { o2 with deadline := core.num.U64.MAX })).val =
        s.nd.own.val.set at_.val { o1 with state := .Assigned, deadline := core.num.U64.MAX } := by
      rw [hset2, hset1, List.set_set, ho2]
    have hdad : dadAtCount eff { s with
        nd := { s.nd with own := arrayMutBack arr1 (put2 { o2 with deadline := core.num.U64.MAX }),
                          generation := gen } } ≤ dadAtCount eff s := by
      unfold dadAtCount
      dsimp only
      rw [hfinal]
      by_cases hlt : at_.val < s.nd.own_len.val
      · rw [List.take_set]
        have htakeGet : (s.nd.own.val.take s.nd.own_len.val)[at_.val]? = some o1 := by
          rw [List.getElem?_take, ite_eq_left hlt]
          exact hb1.2.1
        exact countP_set_le (s.nd.own.val.take s.nd.own_len.val) at_.val htakeGet (fun htrue => by
          simp [dadSlotCanSend] at htrue)
      · have htakeEq : (s.nd.own.val.set at_.val
            { o1 with state := .Assigned, deadline := core.num.U64.MAX }).take s.nd.own_len.val =
            s.nd.own.val.take s.nd.own_len.val := by
          rw [List.take_set, List.set_eq_of_length_le]
          rw [List.length_take]; omega
        rw [htakeEq]
    have hmid : LinkWorkLe eff s { s with
        nd := { s.nd with own := arrayMutBack arr1 (put2 { o2 with deadline := core.num.U64.MAX }),
                          generation := gen } } :=
      ⟨Nat.le_refl _, hdad, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    exact hmid.trans hOwe
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    cases Library.ok_inj h; exact LinkWorkLe.refl eff s

/-- Reconstruct an `ArrayLink` from a full `LinkTuple38` tuple returned by `timers_loop0`. -/
def linkOfTuple38 (r : LinkLayerTop.LinkTuple38) : ArrayLink :=
  let (medium, receive_limit, device_mtu, address, addresses, addresses_len,
       ipv4_broadcasts, broadcasts_capacity, broadcasts_len, neighbours, neighbours_used,
       neighbour_hint, keep_ms, unreachable_ms, resolution_serial,
       own, own_len, cache, routers, base_reachable_ms, reachable_ms, retrans_ms,
       cur_hop_limit, link_mtu, dad_transmits, solicitations, solicit_at,
       random, nonces, generation, router_told, router_next, dests,
       enabled, enabled_at, rs_delay, last_rs, ns_unheld, dest_next,
       owed, owed_start, owed_len, owed_up, owed_up_start, owed_up_len,
       upward_notices, now, due, arp_due, deferred, last_deferral, prior_deferral) := r
  { medium, receive_limit, device_mtu, address, addresses, addresses_len,
    ipv4_broadcasts, broadcasts_capacity, broadcasts_len, neighbours, neighbours_used,
    neighbour_hint, keep_ms, unreachable_ms, resolution_serial,
    nd := { own, own_len, cache, routers, base_reachable_ms, reachable_ms, retrans_ms,
            cur_hop_limit, link_mtu, dad_transmits, solicitations, solicit_at,
            random, nonces, generation, router_told, router_next, dests,
            enabled, enabled_at, rs_delay, last_rs, ns_unheld, dest_next },
    owed, owed_start, owed_len, owed_up, owed_up_start, owed_up_len,
    upward_notices, now, due, arp_due, deferred, last_deferral, prior_deferral }

theorem timers_work_le (eff : U64) {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') : LinkWorkLe eff s s' := by
  have hloop0 : ∀ (st : ArrayLink) (at_ : Usize) (res : LinkLayerTop.LinkTuple38),
      discovery.Link.timers_loop0 Mem st now at_ = ok res →
      LinkWorkLe eff st (linkOfTuple38 res) := by
    delta discovery.Link.timers_loop0
    unfold discovery.Link.timers_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerTop.LinkTuple38) =>
        ∀ st at_ res, f st at_ = ok res → LinkWorkLe eff st (linkOfTuple38 res))
      (Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
        LinkLayerTop.result_admissible_ok _)
      ?_
    intro f ih st at_ res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨st1, hst1, hres⟩ := Library.bind_ok_inv hres
      have h1 : LinkWorkLe eff st st1 := by
        split at hst1
        · exact dad_timer_work_le eff hst1
        · cases Library.ok_inj hst1; exact LinkWorkLe.refl eff st
      obtain ⟨at1, -, hres⟩ := Library.bind_ok_inv hres
      exact h1.trans (ih st1 at1 res hres)
    · cases Library.ok_inj hres
      exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hloop1 : ∀ (st : ArrayLink) (place : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop1 Mem st now place = ok res →
      LinkWorkLe eff st (linkOfStateFields res) := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st place res, f st place = ok res →
          LinkWorkLe eff st (linkOfStateFields res))
      (Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
        LinkLayerTop.result_admissible_ok _)
      ?_
    intro f ih st place res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
    split at hres
    · obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨st1, hst1, hres⟩ := Library.bind_ok_inv hres
      have h1 : LinkWorkLe eff st st1 := by
        split at hst1
        · obtain ⟨⟨_, _⟩, -, hst1⟩ := Library.bind_ok_inv hst1
          simp only [Std.uncurry_apply_pair] at hst1
          obtain ⟨_, -, hst1⟩ := Library.bind_ok_inv hst1
          split at hst1
          · simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hst1
            obtain ⟨⟨entry, put⟩, hidx, hst1⟩ := Library.bind_ok_inv hst1
            simp only [Std.uncurry_apply_pair] at hst1
            obtain ⟨_, -, hst1⟩ := Library.bind_ok_inv hst1
            obtain ⟨_, -, hst1⟩ := Library.bind_ok_inv hst1
            obtain ⟨⟨newDead, back2⟩, hbr, hst1⟩ := Library.bind_ok_inv hst1
            simp only [Std.uncurry_apply_pair] at hst1
            cases Library.ok_inj hst1
            have hback2 : back2 = id := by
              split at hbr
              · obtain ⟨_, -, hbr⟩ := Library.bind_ok_inv hbr
                obtain ⟨_, -, hbr⟩ := Library.bind_ok_inv hbr
                exact (Prod.mk.inj (Library.ok_inj hbr)).2.symm
              · exact (Prod.mk.inj (Library.ok_inj hbr)).2.symm
            subst hback2
            have hb := LinkLayerResCap.slice_index_mut_ok_bounds st.nd.cache place entry put hidx
            refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
            unfold nsAtCount
            dsimp only [id]
            rw [hb.2.2]
            exact LinkLayerTop.asksLeft_same hb.2.1 rfl id
          · obtain ⟨_, -, hst1⟩ := Library.bind_ok_inv hst1
            split at hst1
            · exact neighbour_timer_work_le eff hst1
            · cases Library.ok_inj hst1; exact LinkWorkLe.refl eff st
        · cases Library.ok_inj hst1; exact LinkWorkLe.refl eff st
      obtain ⟨place1, -, hres⟩ := Library.bind_ok_inv hres
      exact h1.trans (ih st1 place1 res hres)
    · cases Library.ok_inj hres
      exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hloop2 : ∀ (st : ArrayLink) (r : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop2 Mem st now r = ok res →
      LinkWorkLe eff st (linkOfStateFields res) := by
    delta discovery.Link.timers_loop2
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st r res, f st r = ok res →
          LinkWorkLe eff st (linkOfStateFields res))
      (Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
        LinkLayerTop.result_admissible_ok _)
      ?_
    intro f ih st r res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
    split at hres
    · obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨st1, hst1, hres⟩ := Library.bind_ok_inv hres
      have h1 : LinkWorkLe eff st st1 := by
        split at hst1
        · obtain ⟨⟨_, _⟩, -, hst1⟩ := Library.bind_ok_inv hst1
          simp only [Std.uncurry_apply_pair] at hst1
          obtain ⟨_, -, hst1⟩ := Library.bind_ok_inv hst1
          obtain ⟨n1, hn1, hst1⟩ := Library.bind_ok_inv hst1
          have hdrop : n1.own = st.nd.own ∧ n1.own_len = st.nd.own_len ∧
              n1.cache = st.nd.cache ∧ n1.ns_unheld = st.nd.ns_unheld ∧
              n1.solicit_at = st.nd.solicit_at ∧ n1.solicitations = st.nd.solicitations ∧
              n1.retrans_ms = st.nd.retrans_ms := by
            unfold nd.Nd.drop_router at hn1
            split_ifs at hn1
            · cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
              obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
              cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact (routers_changed_work_le eff hst1).of_same_parts_trans rfl hdrop.1 hdrop.2.1 hdrop.2.2.1 hdrop.2.2.2.1
            hdrop.2.2.2.2.1 hdrop.2.2.2.2.2.1 rfl rfl hdrop.2.2.2.2.2.2
        · cases Library.ok_inj hst1; exact LinkWorkLe.refl eff st
      obtain ⟨r1, -, hres⟩ := Library.bind_ok_inv hres
      exact h1.trans (ih st1 r1 res hres)
    · cases Library.ok_inj hres
      exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold discovery.Link.timers at h
  obtain ⟨r0, hr0, h⟩ := Library.bind_ok_inv h
  have h0 := hloop0 s 0#usize r0 hr0
  obtain ⟨r1, hr1, h⟩ := Library.bind_ok_inv h
  have h1 := hloop1 _ 0#usize r1 hr1
  obtain ⟨r2, hr2, h⟩ := Library.bind_ok_inv h
  have h2 := hloop2 _ 0#usize r2 hr2
  obtain ⟨due, -, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact (h0.trans h1).trans (h2.trans (LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))

theorem expire_anycast_owed_work_le (eff : U64) {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') : LinkWorkLe eff s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.expire_anycast_owed_loop Mem st now size k = ok res →
      LinkWorkLe eff st (linkOfStateFields res) := by
    intro size
    delta discovery.Link.expire_anycast_owed_loop
    unfold discovery.Link.expire_anycast_owed_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res →
          LinkWorkLe eff st (linkOfStateFields res))
      (Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
        LinkLayerTop.result_admissible_ok _)
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, -, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨expired, -, hres⟩ := Library.bind_ok_inv hres
      cases expired with
      | true =>
        rw [ite_eq_left rfl] at hres
        obtain ⟨⟨_, st1⟩, hpop, hres⟩ := Library.bind_ok_inv hres
        simp only [Std.uncurry_apply_pair] at hres
        exact (pop_owed_work_le eff hpop).1.trans (ih st1 k res hres)
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hres
        obtain ⟨k1, -, hres⟩ := Library.bind_ok_inv hres
        exact ih st k1 res hres
    · cases Library.ok_inj hres
      exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨res, hres, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact hloop (Slice.len sl) s 0#usize res hres

theorem prune_owed_work_le (eff : U64) {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') : LinkWorkLe eff s s' := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
  have h1 : LinkWorkLe eff s s1 := by
    split at hs1
    · exact timers_work_le eff hs1
    · cases Library.ok_inj hs1; exact LinkWorkLe.refl eff s
  exact h1.trans (expire_anycast_owed_work_le eff h)

end StackGlue.Poll

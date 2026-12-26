import StackProofs.Top.Glue.PollRankLowerLink
import LinkLayer.Effect.Discovery.TimersWalk
import LinkLayer.Effect.Discovery.Unsendable6

/-! Same-clock Link emission budget across `apply6`, ND timers, and
owed-frame pruning. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace StackGlue.Poll

private theorem forget6_work_le (eff : U64) {s s' : ArrayLink} {place : Usize}
    (h : discovery.Link.forget6 Mem s place = ok s') : LinkWorkLe eff s s' := by
  obtain ⟨row, read, _, _⟩ := LinkLayerResCap.forget6_fields h
  obtain ⟨cache, set, run⟩ := LinkLayerNdCore.forget6_spec s place read
  obtain rfl := Library.ok_inj (run.symm.trans h)
  refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
  unfold nsAtCount
  rw [set]
  by_cases held : row.address = 0#u128
  · have : Finite U128 := .of_injective (fun a : U128 => a.bv.toFin) fun _ _ same =>
      UScalar.eq_of_val_eq (congrArg Fin.val same)
    unfold LinkLayerTop.asksLeft
    refine Nat.add_le_add (countP_set_le _ _ read (by simp [LinkLayerTop.rowAskable, nd.NO_NEIGHBOUR6]))
      (Set.ncard_le_ncard fun a ⟨nz, none_, may⟩ => ⟨nz, fun n mem => ?_,
        whenSpaced_early (whenRank_noted_other fun same => nz (held ▸ ip6Of_inj same)) may⟩)
    obtain ⟨j, inJ, rfl⟩ := List.getElem_of_mem mem
    by_cases same : j = place.val
    · subst same
      rw [List.getElem?_eq_getElem inJ, Option.some.injEq] at read
      exact (read ▸ held).symm ▸ nz.symm
    · exact none_ _ (List.mem_of_getElem? (i := j) (by simp [Ne.symm same]))
  · exact LinkLayerTop.asksLeft_lost whenSpaced_early read held (by simp [nd.NO_NEIGHBOUR6])

private theorem unsendable6_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {place : Usize}
    (h : discovery.Link.unsendable6 Mem s now place = ok s') : LinkWorkLe eff s s' := by
  obtain ⟨_, _, run⟩ := LinkEffect.unsendable6_run h
  cases run with
  | stays _ | full _ _ => exact LinkWorkLe.refl eff s
  | ends _ giveUp forget => exact (give_up_place_work_le eff giveUp).trans (forget6_work_le eff forget)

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
    | forget _ forgotten => exact hR.trans (forget6_work_le eff forgotten)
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
                          generation := gen },
        due := 0#u64 } :=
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
  have walk := LinkLayerArp.timers_walk h
  clear h
  induction walk with
  | refl => exact LinkWorkLe.refl eff _
  | tail _ step ih =>
    refine ih.trans ?_
    cases step with
    | dad _ _ _ run => exact dad_timer_work_le eff run
    | neighbour _ _ timer run =>
      exact (timer.elim (fun eq => eq ▸ LinkWorkLe.refl eff _) (neighbour_timer_work_le eff)).trans
        (unsendable6_work_le eff run)
    | router _ _ _ _ drop run =>
      have hrun := routers_changed_work_le eff run
      rw [LinkEffect.drop_router_frame Mem drop] at hrun
      exact hrun.of_same_parts_trans rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | due _ => exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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

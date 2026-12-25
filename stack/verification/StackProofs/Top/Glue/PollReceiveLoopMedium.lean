import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Effect.Arp
import LinkLayer.Effect.Learn
import LinkLayer.Effect.Arrive

/-! # Link ingress preserves the link medium

Every step reachable from `Link::arrive` leaves `medium` unchanged, on both the
bare-IP and Ethernet paths. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp

set_option autoImplicit false

namespace StackGlue.Poll

private def tuple22Medium (r : LinkLayerNdCore.LinkStateFields) : Medium :=
  r.1

private def tuple43Medium (r : LinkLayerTop.LinkTuple38) : Medium :=
  r.1

private theorem schedule_keeps_medium {s s' : ArrayLink} {at_ : U64}
    (h : Link.schedule Mem s at_ = ok s') : s'.medium = s.medium :=
  (LinkEffect.schedule_keeps_parts Mem h).medium

private theorem queue_up_keeps_medium {s s' : ArrayLink} {item : OwedUp} {limit : Usize}
    {b : Bool} (h : Link.queue_up Mem s item limit = ok (b, s')) : s'.medium = s.medium :=
  (LinkEffect.queue_up_keeps_parts Mem h).medium

private theorem owe_up_keeps_medium {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : s'.medium = s.medium :=
  queue_up_keeps_medium h

private theorem owe_keeps_medium {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (h : Link.owe Mem s owed = ok (b, s')) : s'.medium = s.medium :=
  (LinkEffect.owe_keeps_parts Mem h).medium

private theorem owe_nd_keeps_medium {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd Mem s out = ok (b, s')) : s'.medium = s.medium :=
  (LinkEffect.owe_nd_keeps_parts Mem h).medium

private theorem pop_owed_keeps_medium {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (h : Link.pop_owed Mem s offset = ok (item, s')) : s'.medium = s.medium :=
  (LinkEffect.pop_owed_keeps_parts Mem h).medium

private theorem advance_keeps_medium {s s' : ArrayLink} {now : U64}
    (h : Link.advance Mem s now = ok s') : s'.medium = s.medium := by
  rw [LinkEffect.advance_eq, ok.injEq] at h
  rw [← h]
  rfl

private theorem note_ns_evicted_keeps_medium {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]

private theorem owe_parameters_keeps_medium {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.owe_parameters at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨accepted, _, owe, h⟩ := bind_pair_ok_elim h
  have kept := owe_up_keeps_medium owe
  cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h <;>
    rw [← h] <;> exact kept

private theorem routers_changed_keeps_medium {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · have kept := owe_parameters_keeps_medium h
    exact kept
  · rw [ok.injEq] at h; rw [← h]

private theorem pass_router_keeps_medium {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_keeps_medium h
    exact kept

private theorem remove_router_keeps_medium {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.remove_router Mem s router = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_keeps_medium h
    exact kept

private theorem drop_owed_na_to_keeps_medium {s s' : ArrayLink} {destination : U128}
    (h : discovery.Link.drop_owed_na_to Mem s destination = ok s') : s'.medium = s.medium := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_to_loop Mem st destination size k = ok res →
      tuple22Medium res = st.medium := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Medium res = st.medium)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Medium res = st.medium))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        exact (ih st1 k res hres).trans (pop_owed_keeps_medium hpop)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact ht

private theorem fail_resolution6_keeps_medium {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨readNd, token, read, h⟩ := bind_pair_ok_elim h
  have sameNd : readNd = s.nd := by
    split at read
    · obtain ⟨_, -, read⟩ := bind_ok_elim read
      obtain ⟨_, -, read⟩ := bind_ok_elim read
      exact (Prod.mk.inj (Library.ok_inj read)).1.symm
    · exact (Prod.mk.inj (Library.ok_inj read)).1.symm
  subst readNd
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨b, s1, hqu, h⟩ := bind_pair_ok_elim h
  have h1 := queue_up_keeps_medium hqu
  cases b with
  | false => rw [ite_eq_right Bool.false_ne_true, ok.injEq] at h; rw [← h]; exact h1
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨s2, hdrop, h⟩ := bind_ok_elim h
    have h2 := (drop_owed_na_to_keeps_medium hdrop).trans h1
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s3, h3, hpass⟩ := bind_ok_elim h
    have h4 := pass_router_keeps_medium hpass
    split at h3
    · obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      exact h4.trans ((schedule_keeps_medium h3).trans h2)
    · rw [ok.injEq] at h3; subst h3; exact h4.trans h2

private theorem resolve_owed_na_keeps_medium {s s' : ArrayLink} {now : U64}
    {destination : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now destination en = ok s') : s'.medium = s.medium := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize)
      (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.resolve_owed_na_loop Mem st now destination link size k = ok res →
      tuple22Medium res = st.medium := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Medium res = st.medium)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Medium res = st.medium))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨item, -, hres⟩ := bind_ok_elim hres
      cases item with
      | Arp _ =>
        dsimp only at hres
        obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
      | Nd out =>
        dsimp only at hres
        split at hres
        · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
          split at hres
          · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
            exact (ih st1 k res hres).trans (pop_owed_keeps_medium hpop)
          · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
            have kept := ih _ k1 res hres
            exact kept
        · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
          exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨sl, -, h⟩ := bind_ok_elim h
    obtain ⟨res, hlp, h⟩ := bind_ok_elim h
    have ht := hloop en.link (Slice.len sl) s 0#usize res hlp
    rw [← ok.injEq.mp h]
    exact ht

private theorem finish_apply6_keeps_medium {s s' : ArrayLink} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at_ place = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h; dsimp only at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : s1.medium = s.medium := by
    have kept := schedule_keeps_medium hs1
    exact kept
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : s2.medium = s1.medium := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_keeps_medium hs2
  exact (resolve_owed_na_keeps_medium h).trans (h2.trans h1)

private theorem give_up_place_keeps_medium {s s' : ArrayLink} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Mem s ev = ok (b, s')) : s'.medium = s.medium := by
  cases (LinkEffect.give_up_place_effect Mem s ev b s').mp h with
  | resolving _ _ _ queue => exact queue_up_keeps_medium queue
  | idle => rfl

private theorem apply6_keeps_medium {s s' : ArrayLink} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now address after1 actions confirmed = ok s') :
    s'.medium = s.medium := by
  have routersKeep {s1 : ArrayLink}
      (routers : LinkEffect.Apply6Routers Mem s address actions.routers s1) :
      s1.medium = s.medium := by
    cases routers with
    | keep => rfl
    | remove _ run => exact remove_router_keeps_medium run
  have evictionKeeps {before after : ArrayLink} {fresh : Bool} {row : nd.Neighbour6}
      (eviction : LinkEffect.Apply6Evict Mem before fresh row after) :
      after.medium = before.medium := by
    cases eviction with
    | keep => rfl
    | note _ _ giveUp note =>
      exact (note_ns_evicted_keeps_medium note).trans (give_up_place_keeps_medium giveUp)
  cases (LinkEffect.apply6_effect Mem s now address after1 actions confirmed s').mp h with
  | unreachable routers _ fail =>
    exact (fail_resolution6_keeps_medium fail).trans (routersKeep routers)
  | kept settle rest =>
    have routerStep := routersKeep settle.routers
    cases rest with
    | absent _ | full _ _ _ | exhaustedFresh | exhaustedUpdate => exact routerStep
    | forget _ _ _ note _ _ => exact (note_ns_evicted_keeps_medium note).trans routerStep
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact (give_up_place_keeps_medium giveUp).trans routerStep
    | fresh _ _ _ _ place | update _ place =>
      have finished := finish_apply6_keeps_medium place.finish
      rw [LinkEffect.resolution_for_state Mem place.allocation] at finished
      exact finished.trans ((evictionKeeps place.evict).trans routerStep)

private theorem neighbour_timer_keeps_medium {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.neighbour_timer at h
  split at h
  · exact apply6_keeps_medium h
  · cases hr : n.entry.reach <;> rw [hr] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_keeps_medium h
      · rw [ok.injEq] at h; rw [← h]
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_keeps_medium h
      · rw [ok.injEq] at h; rw [← h]
    · rw [ok.injEq] at h; rw [← h]
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_keeps_medium h
      · rw [ok.injEq] at h; rw [← h]
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_keeps_medium h
      · rw [ok.injEq] at h; rw [← h]

private theorem dad_timer_keeps_medium {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_timer Mem s now at_ = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, s1, howe, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq] at h; rw [← h]
    have kept := owe_up_keeps_medium howe
    exact kept
  · rw [ok.injEq] at h; rw [← h]

theorem timers_keeps_medium {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') : s'.medium = s.medium := by
  have hloop0 : ∀ (st : ArrayLink) (at_ : Usize) (res : LinkTuple38),
      discovery.Link.timers_loop0 Mem st now at_ = ok res → tuple43Medium res = st.medium := by
    delta discovery.Link.timers_loop0
    unfold discovery.Link.timers_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple38) =>
        ∀ st at_ res, f st at_ = ok res → tuple43Medium res = st.medium)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple38 => tuple43Medium res = st.medium))
      ?_
    intro f ih st at_ res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : st1.medium = st.medium := by
        split at hst1
        · exact dad_timer_keeps_medium hst1
        · rw [ok.injEq] at hst1; rw [← hst1]
      obtain ⟨at1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 at1 res hres).trans h1
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  have hloop1 : ∀ (st : ArrayLink) (place : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop1 Mem st now place = ok res → tuple22Medium res = st.medium := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st place res, f st place = ok res → tuple22Medium res = st.medium)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Medium res = st.medium))
      ?_
    intro f ih st place res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : st1.medium = st.medium := by
        split at hst1
        · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
          obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            rw [ok.injEq] at hst1; rw [← hst1]
          · obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            split at hst1
            · exact neighbour_timer_keeps_medium hst1
            · rw [ok.injEq] at hst1; rw [← hst1]
        · rw [ok.injEq] at hst1; rw [← hst1]
      obtain ⟨place1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 place1 res hres).trans h1
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  have hloop2 : ∀ (st : ArrayLink) (r : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop2 Mem st now r = ok res → tuple22Medium res = st.medium := by
    delta discovery.Link.timers_loop2
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st r res, f st r = ok res → tuple22Medium res = st.medium)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Medium res = st.medium)) ?_
    intro f ih st r res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨next, hnext, hres⟩ := bind_ok_elim hres
      have kept : next.medium = st.medium := by
        split at hnext
        · obtain ⟨_, _, -, hnext⟩ := bind_pair_ok_elim hnext
          obtain ⟨_, -, hnext⟩ := bind_ok_elim hnext
          obtain ⟨_, -, hnext⟩ := bind_ok_elim hnext
          have kept' := routers_changed_keeps_medium hnext
          exact kept'
        · rw [ok.injEq] at hnext; rw [← hnext]
      obtain ⟨r1, -, hres⟩ := bind_ok_elim hres
      exact (ih next r1 res hres).trans kept
    · rw [ok.injEq] at hres; subst res; rfl
  unfold discovery.Link.timers at h
  obtain ⟨r0, hr0, h⟩ := bind_ok_elim h
  have ht0 := hloop0 s 0#usize r0 hr0
  obtain ⟨r1, hr1, h⟩ := bind_ok_elim h
  have ht1 := hloop1 _ 0#usize r1 hr1
  obtain ⟨r2, hr2, h⟩ := bind_ok_elim h
  have ht2 := hloop2 _ 0#usize r2 hr2
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact ht2.trans (ht1.trans ht0)

private theorem expire_anycast_owed_keeps_medium {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') : s'.medium = s.medium := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.expire_anycast_owed_loop Mem st now size k = ok res →
      tuple22Medium res = st.medium := by
    intro size
    delta discovery.Link.expire_anycast_owed_loop
    unfold discovery.Link.expire_anycast_owed_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Medium res = st.medium)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Medium res = st.medium))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        exact (ih st1 k res hres).trans (pop_owed_keeps_medium hpop)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact ht

private theorem prune_owed_keeps_medium {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') : s'.medium = s.medium := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : s1.medium = s.medium := by
    split at hs1
    · exact timers_keeps_medium hs1
    · rw [ok.injEq] at hs1; rw [← hs1]
  exact (expire_anycast_owed_keeps_medium h).trans h1

private theorem router_lifetime_keeps_medium {s s' : ArrayLink} {now : U64} {router : U128}
    {seconds : U16} (h : discovery.Link.router_lifetime Mem s now router seconds = ok s') :
    s'.medium = s.medium := by
  unfold discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      have kept := routers_changed_keeps_medium h
      exact kept
    · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨next, update, h⟩ := bind_ok_elim h
        have h1 := routers_changed_keeps_medium update
        exact (schedule_keeps_medium h).trans h1
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨next, update, h⟩ := bind_ok_elim h
      rw [ok.injEq] at update; subst next
      have kept := schedule_keeps_medium h
      exact kept

private theorem refresh_deadlines_keeps_medium {s s' : ArrayLink}
    (h : discovery.Link.refresh_deadlines Mem s = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.refresh_deadlines at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]

private theorem router_advertised_keeps_medium {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {rd : ndwire.Read}
    (h : discovery.Link.router_advertised Mem s now env rd = ok s') : s'.medium = s.medium := by
  have report_keeps {before s2 s3 : ArrayLink} {told : U128}
      (report : LinkEffect.RaReport Mem before told s2 s3) : s3.medium = s2.medium := by
    cases report with
    | report _ owe => exact owe_parameters_keeps_medium owe
    | quiet _ => rfl
  have solicit_keeps (st : ArrayLink) (seconds : U16) :
      (LinkEffect.raSolicited seconds st).medium = st.medium := by
    unfold LinkEffect.raSolicited
    split <;> rfl
  have deadlines_keep {st out : ArrayLink} {timing : Bool}
      (deadlines : LinkEffect.RaDeadlines Mem st timing out) : out.medium = st.medium := by
    cases deadlines with
    | refresh _ refresh _ =>
      have kept := refresh_deadlines_keeps_medium refresh
      exact kept
    | keep _ => rfl
  cases (LinkEffect.router_advertised_effect Mem s now env rd s').mp h with
  | other _ => rfl
  | advertised steps =>
    have h0 := apply6_keeps_medium steps.apply6
    have h1 := router_lifetime_keeps_medium steps.lifetime
    have h2 := report_keeps steps.report
    have h4 := deadlines_keep steps.deadlines
    exact h4.trans ((solicit_keeps _ _).trans (h2.trans (h1.trans h0)))

private theorem found_duplicate_keeps_medium {s s' : ArrayLink} {at_ : Usize}
    (h : discovery.Link.found_duplicate Mem s at_ = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  have kept := owe_up_keeps_medium hs1
  exact kept

private theorem advertised_keeps_medium {s s' : ArrayLink} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.advertised Mem s now target flags tlla = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.advertised at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · exact found_duplicate_keeps_medium h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        exact apply6_keeps_medium h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    exact apply6_keeps_medium h

private theorem redirected_keeps_medium {s s' : ArrayLink} {now : U64}
    {target destination : U128} {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.redirected Mem s now target destination tlla = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.redirected at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]
    have kept := apply6_keeps_medium hs1
    exact kept

private theorem admit_solicited_keeps_medium {s s' : ArrayLink} {now : U64} {b : Bool}
    (h : discovery.Link.admit_solicited Mem s now = ok (b, s')) : s'.medium = s.medium := by
  cases (LinkEffect.admit_solicited_effect Mem s now b s').mp h with
  | run _ prune _ =>
    cases prune with
    | pruned _ run => exact prune_owed_keeps_medium run
    | spare => rfl

private theorem solicited_keeps_medium {s s' : ArrayLink} {now : U64} {env : ndwire.Envelope}
    {target : U128} {read : ndwire.Read}
    (h : discovery.Link.solicited Mem s now env target read = ok s') : s'.medium = s.medium := by
  unfold discovery.Link.solicited at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · exact found_duplicate_keeps_medium h
      · rw [ok.injEq] at h; rw [← h]
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨b2, s1, hs1, h⟩ := bind_pair_ok_elim h
        have h1 := admit_solicited_keeps_medium hs1
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]; exact h1
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 := (apply6_keeps_medium hs2).trans h1
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨o1, -, h⟩ := bind_ok_elim h
          cases o1 with
          | none => rw [ok.injEq] at h; rw [← h]; exact h2
          | some _ =>
            dsimp only at h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
              rw [ok.injEq] at h; rw [← h]
              exact (owe_nd_keeps_medium hs4).trans h2
            · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
              rw [ok.injEq] at h; rw [← h]
              exact (owe_nd_keeps_medium hs4).trans h2
      · rw [ok.injEq] at h; rw [← h]

private theorem discovery_keeps_medium {s s' : ArrayLink} {now : U64}
    {from_ : Std.Array U8 6#usize} {p : Slice U8} {b : Bool}
    (h : discovery.Link.discovery Mem s now from_ p = ok (b, s')) : s'.medium = s.medium := by
  unfold discovery.Link.discovery at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    | some env =>
      obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
      have h1 : s1.medium = s.medium := by
        split at hs1
        · exact timers_keeps_medium hs1
        · rw [ok.injEq] at hs1; rw [← hs1]
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨o1, -, h⟩ := bind_ok_elim h
        cases o1 with
        | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
        | some rd =>
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 : s2.medium = s1.medium := by
            split at hs2
            · exact expire_anycast_owed_keeps_medium hs2
            · rw [ok.injEq] at hs2; rw [← hs2]
          cases hh : rd.header <;> rw [hh] at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h2.trans h1
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (router_advertised_keeps_medium hs3).trans (h2.trans h1)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (solicited_keeps_medium hs3).trans (h2.trans h1)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (advertised_keeps_medium hs3).trans (h2.trans h1)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (redirected_keeps_medium hs3).trans (h2.trans h1)

private theorem learn_keeps_medium {s s' : ArrayLink} {address : U32}
    {link : Std.Array U8 6#usize} {now : U64} {insert : Insert} {announced : Announced} {b : Bool}
    (h : Link.learn Mem s address link now insert announced = ok (b, s')) : s'.medium = s.medium := by
  cases (LinkEffect.learn_effect Mem s address link now insert announced b s').mp h with
  | group | locked | refused | full => rfl
  | merged _ _ _ _ _ _ _ remember =>
    rw [(LinkEffect.remember_neighbour_effect Mem _ _ _).mp remember |>.frame]
  | added _ _ _ _ _ _ _ _ _ _ _ remember =>
    rw [(LinkEffect.remember_neighbour_effect Mem _ _ _).mp remember |>.frame]

private theorem arp_keeps_medium {s s' : ArrayLink} {now : U64} {p : Slice U8}
    (h : Link.arp Mem s now p = ok s') : s'.medium = s.medium := by
  cases (LinkEffect.arp_effect Mem s now p s').mp h with
  | undecoded | refused | unaddressed | badSender | groupSender | groupTarget => rfl
  | elsewhere _ _ _ _ _ _ merged _ => exact learn_keeps_medium merged
  | toUs _ _ _ _ _ _ merged _ add answer =>
    have h1 := learn_keeps_medium merged
    have h2 : ∀ {a b : ArrayLink} {sender : U32} {senderLink : Std.Array U8 6#usize}
        {ann : Announced} {m : Bool},
        LinkEffect.ArpAdd Mem a now sender senderLink ann m b → b.medium = a.medium := by
      intro a b _ _ _ _ ha
      cases ha with
      | merged => rfl
      | added learn => exact learn_keeps_medium learn
    have h3 : ∀ {a b : ArrayLink} {d : fictionet_proto_link.arp.Decoded}
        {senderLink : Std.Array U8 6#usize} {sender target : U32},
        LinkEffect.ArpAnswer Mem a d senderLink sender target b → b.medium = a.medium := by
      intro a b _ _ _ _ hans
      cases hans with
      | request _ owe => exact owe_keeps_medium owe
      | other _ _ => rfl
    exact (h3 answer).trans ((h2 add).trans h1)

private theorem arp_frame_keeps_medium {s s' : ArrayLink} {p : Slice U8}
    (h : Link.arp_frame Mem s p = ok s') : s'.medium = s.medium :=
  LinkEffect.arp_frame_preserves (P := fun st => st.medium = s.medium) rfl
    (fun prev run => (timers_keeps_medium run).trans prev)
    (fun prev run => (prune_owed_keeps_medium run).trans prev)
    (fun prev run => (arp_keeps_medium run).trans prev) h

private theorem client_keeps_medium {s s' : ArrayLink} {from_ : Std.Array U8 6#usize}
    {kind : U16} {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (h : Link.client Mem s from_ kind cast data = ok (a, s')) : s'.medium = s.medium := by
  unfold Link.client at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none =>
      dsimp only at h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact arp_frame_keeps_medium hs1
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    | some _ =>
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
          have h1 := discovery_keeps_medium hs1
          split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1)
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

/-- A Link arrival preserves the link medium on both bare IP and Ethernet. -/
theorem link_arrive_keeps_medium {l l' : ArrayLink} {now : U64}
    {frame : Slice U8} {answer : _}
    (run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Mem l now { bytes := frame } = ok (answer, l')) : l'.medium = l.medium := by
  cases (LinkEffect.arrive_effect Mem l now { bytes := frame } (answer, l')).mp run with
  | overLimitIp _ med _ => exact med.symm
  | ip _ med _ _ => exact med.symm
  | overLimitEth _ med adv _ => exact (advance_keeps_medium adv).trans med.symm
  | fast4 _ med adv _ _ _ => exact (advance_keeps_medium adv).trans med.symm
  | @short _ afterState _ _ med adv _ _ _ shortRun =>
    have h1 : afterState.medium = l.medium := (advance_keeps_medium adv).trans med.symm
    rcases LinkEffect.arrive_short_client_or_drop shortRun with same | ⟨_, _, _, _, client⟩
    · have sameState : l' = afterState := congrArg Prod.snd same
      rw [sameState]
      exact h1
    · exact (client_keeps_medium client).trans h1
  | @eth _ afterState _ _ med adv _ ethRun _ _ =>
    have h1 : afterState.medium = l.medium := (advance_keeps_medium adv).trans med.symm
    cases ethRun with
    | decodeErr | tagged | otherUnicast | llc => exact h1
    | client _ _ _ _ _ _ _ client => exact (client_keeps_medium client).trans h1

#print axioms link_arrive_keeps_medium

end StackGlue.Poll

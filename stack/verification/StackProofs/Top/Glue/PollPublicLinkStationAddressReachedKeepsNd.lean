import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedKeepsCore

/-! # The station's address across Neighbor Discovery's timers and cache changes -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll.StationKeeps

/-! ## Public ND mutators (`discovery.Link.*`) -/

theorem give_up_place_station_same {s s' : ArrayLink} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Mem s ev = ok (b, s')) : StationSame s s' := by
  cases (LinkEffect.give_up_place_effect Mem s ev b s').mp h with
  | resolving _ _ _ queue => exact queue_up_station_same' queue
  | idle => exact ⟨rfl, rfl, rfl⟩

theorem apply6_station_same {s s' : ArrayLink} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now address after1 actions confirmed = ok s') :
    StationSame s s' := by
  have routersKeepArp {s1 : ArrayLink}
      (routers : LinkEffect.Apply6Routers Mem s address actions.routers s1) :
      StationSame s s1 := by
    cases routers with
    | keep => exact StationSame.refl s
    | remove _ run => exact remove_router_station_same run
  have evictionKeepsArp {before after : ArrayLink} {fresh : Bool} {row : nd.Neighbour6}
      (eviction : LinkEffect.Apply6Evict Mem before fresh row after) :
      StationSame before after := by
    cases eviction with
    | keep => exact StationSame.refl before
    | note _ _ giveUp note =>
      exact (give_up_place_station_same giveUp).trans (note_ns_evicted_station_same note)
  cases (LinkEffect.apply6_effect Mem s now address after1 actions confirmed s').mp h with
  | unreachable routers _ fail =>
    exact (routersKeepArp routers).trans (fail_resolution6_station_same fail)
  | kept settle rest =>
    have routerStep := routersKeepArp settle.routers
    cases rest with
    | absent _ | full _ _ _ | exhaustedFresh | exhaustedUpdate => exact routerStep
    | forget _ _ _ note _ _ =>
      have resetKeepsArp := note_ns_evicted_station_same note
      exact routerStep.trans resetKeepsArp
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact routerStep.trans (give_up_place_station_same giveUp)
    | fresh _ _ _ _ place | update _ place =>
      have finished := finish_apply6_station_same place.finish
      rw [LinkEffect.resolution_for_state Mem place.allocation] at finished
      exact (routerStep.trans (evictionKeepsArp place.evict)).trans finished

theorem neighbour_timer_station_same {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') : StationSame s s' := by
  unfold discovery.Link.neighbour_timer at h
  split at h
  · exact apply6_station_same h
  · cases hr : n.entry.reach <;> rw [hr] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_same h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_same h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_same h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_same h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem confirm6_station_same {s s' : ArrayLink} {now : U64}
    {confirm : fictionet_interface_packets.Confirm}
    (h : discovery.Link.confirm6 Mem s now confirm = ok s') : StationSame s s' := by
  unfold discovery.Link.confirm6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    exact apply6_station_same h

theorem sending6_station_same {s s' : ArrayLink} {now : U64} {address destination : U128}
    (h : discovery.Link.sending6 Mem s now address destination = ok s') :
    StationSame s s' := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : StationSame s s1 := by
      split at hs1
      · obtain ⟨_, -, hs1⟩ := bind_ok_elim hs1
        rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
      have h2 : StationSame s1 s2 := by
        split at hs2
        · exact neighbour_timer_station_same hs2
        · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact (h1.trans h2).trans (apply6_station_same h)
      · rw [ok.injEq] at h; rw [← h]; exact h1.trans h2

theorem dad_timer_station_same {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_timer Mem s now at_ = ok s') : StationSame s s' := by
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
    exact station_of_eq (owe_up_station_same howe)
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem timers_station_same {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') : StationSame s s' := by
  have hloop0 : ∀ (st : ArrayLink) (at_ : Usize) (res : LinkTuple38),
      discovery.Link.timers_loop0 Mem st now at_ = ok res → tuple43Station res = stationTriple st := by
    delta discovery.Link.timers_loop0
    unfold discovery.Link.timers_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple38) =>
        ∀ st at_ res, f st at_ = ok res → tuple43Station res = stationTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple38 => tuple43Station res = stationTriple st))
      ?_
    intro f ih st at_ res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : StationSame st st1 := by
        split at hst1
        · exact dad_timer_station_same hst1
        · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨at1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 at1 res hres).trans (triple_of_stationSame h1)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  have hloop1 : ∀ (st : ArrayLink) (place : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop1 Mem st now place = ok res → tuple22Station res = stationTriple st := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st place res, f st place = ok res → tuple22Station res = stationTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Station res = stationTriple st))
      ?_
    intro f ih st place res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : StationSame st st1 := by
        split at hst1
        · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
          obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            split at hst1
            · exact neighbour_timer_station_same hst1
            · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
        · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨place1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 place1 res hres).trans (triple_of_stationSame h1)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  have hloop2 : ∀ (st : ArrayLink) (r : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop2 Mem st now r = ok res → tuple22Station res = stationTriple st := by
    delta discovery.Link.timers_loop2
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st r res, f st r = ok res → tuple22Station res = stationTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Station res = stationTriple st)) ?_
    intro f ih st r res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨next, hnext, hres⟩ := bind_ok_elim hres
      have kept : StationSame st next := by
        split at hnext
        · obtain ⟨_, _, -, hnext⟩ := bind_pair_ok_elim hnext
          obtain ⟨_, -, hnext⟩ := bind_ok_elim hnext
          obtain ⟨_, -, hnext⟩ := bind_ok_elim hnext
          have kept := routers_changed_station_same hnext
          exact kept
        · rw [ok.injEq] at hnext
          subst next
          exact ⟨rfl, rfl, rfl⟩
      obtain ⟨r1, -, hres⟩ := bind_ok_elim hres
      exact (ih next r1 res hres).trans (triple_of_stationSame kept)
    · rw [ok.injEq] at hres
      subst res
      rfl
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
  exact stationSame_of_triple (ht2.trans (ht1.trans ht0))

theorem resolve6_now_station_same {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now Mem s now address = ok s') : StationSame s s' := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
          have h1 := note_ns_evicted_station_same hs1
          obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact h1
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact h1
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              exact h1.trans (station_of_eq (apply6_station_same h))
        · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              exact apply6_station_same h
        · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem resolve6_station_same {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6 Mem s now address = ok s') : StationSame s s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : StationSame s s1 := by
      split at hs1
      · exact timers_station_same hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
    exact h1.trans (resolve6_now_station_same h)

theorem expire_anycast_owed_station_same {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') : StationSame s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.expire_anycast_owed_loop Mem st now size k = ok res →
      tuple22Station res = stationTriple st := by
    intro size
    delta discovery.Link.expire_anycast_owed_loop
    unfold discovery.Link.expire_anycast_owed_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Station res = stationTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Station res = stationTriple st))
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
        exact (ih st1 k res hres).trans (triple_of_stationSame (pop_owed_station_same hpop))
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact stationSame_of_triple ht

theorem prune_owed_station_same {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') : StationSame s s' := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : StationSame s s1 := by
    split at hs1
    · exact timers_station_same hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
  exact h1.trans (expire_anycast_owed_station_same h)

end StackGlue.Poll.StationKeeps
